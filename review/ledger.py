"""The proof obligations of the archive and the evidence for each (writes review/OBLIGATIONS.tsv and review/EVIDENCE.tsv).

Three layers: STATEMENTS.tsv (the numbered results of the paper, layer 1, with the rows that support them),
OBLIGATIONS.tsv (computational obligations, layer 2) and EVIDENCE.tsv (evidence for each, layer 3).
An obligation is one computational statement used by a proof: a row of checks.tsv of kind proof (PROOF_MAP.tsv).
Rows of kind numerical, build or test are listed with their kind but are not proof obligations. Rows that the paper
names as independent cross-checks of another row (CROSS_CHECKS below) are listed but not counted as needed.

Evidence, one line of EVIDENCE.tsv each, never counted twice for an obligation:
  - INDEPENDENT: an obligation of an independent verifier (review/verifiers/), read from review/out/ only if the
    file is listed, with its SHA-256, in review/out/RUN.json of a complete run of verify.py --certificates whose
    verifier versions equal VERIFIERS.json. COVER below states which verifier obligations together cover a row.
  - RERUN: a log of a release check (reference_logs/release_check*/) of the original programs. A log counts only if
      * its first line, when it records a command, equals the row's command (or the part's, RUN_PARTS.tsv);
      * its output satisfies the row's pattern of checks.tsv (all positive terms, no negative term);
      * for a row split over several logs (RUN_PARTS.tsv), every listed part passes, and chunk counts add up;
      * its exit status: "recorded" when the log ends with the driver's end line (exit=0, verdict=PASS) or a
        report*.md of its folder gives PASS for the row; otherwise "not recorded".
    A log with only a start line, an interrupted or timed-out run, a failed pattern or a different command is
    rejected (it is listed in EVIDENCE.tsv as REJECTED, with the reason, and supports nothing).
  - ORIGINAL_LOG: logs of the original runs (reference_logs/original_runs/), only where RUN_PARTS.tsv links them to a
    row part by part; they must satisfy the same patterns.

Status of an obligation (the strongest evidence that covers it completely):
  INDEPENDENT_VERIFIED > RERUN_VERIFIED (command, output and exit status recorded) > RERUN_OUTPUT_ONLY (command or
  exit status not recorded in the log) > ORIGINAL_LOG_ONLY > NO_ACCEPTED_LOG.
Usage: python3 review/ledger.py   (after python3 review/verify.py --certificates)
"""
import csv, glob, hashlib, io, json, os, re, sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
R_ = os.path.join(HERE, 'review')
sys.path.insert(0, HERE)
import reproduce as RP

# Rows that Section 8 calls an independent route or a direct scan for a statement proved by another row.
CROSS_CHECKS = {'T18_cfg': 'T18_hull', 'T18_route': 'T18_hull', 'T18_scan': 'T18_hull',
                # v2.30: the unsafe sides of Theorems 13, 14 and Proposition 15 follow from the unsafe side of Theorem 18
                # (main text, proofs for every size); the leading faces along the families are a cross-check
                'P13_faces': 'T18_unsafe'}
# v2.20: rows that the paper itself marks as diagnostic (not used in the proof); listed, not counted as needed.
# v2.31: rows whose results (Theorems S71, S73, S74, S76, S85, Propositions S81, S86, S87) were removed from Online Resource 1
# with the earlier route of Sections S3.5-S3.6 (review/history/EARLIER_ROUTE_S3_5_S3_6.md); they are not proof obligations
REMOVED_RESULTS = {'Theorem S71', 'Theorem S73', 'Theorem S74', 'Lemma S75', 'Theorem S76', 'Proposition S77', 'Proposition S80',
                   'Proposition S81', 'Theorem S85', 'Proposition S86', 'Proposition S87'}
HISTORY = {'T93', 'T95', 'T96', 'T98', 'T107', 'P108', 'P109', 'P103_sym', 'P103_sym2'}
DIAGNOSTIC = {'P113_vert': 'checks.tsv: "diagnostic, not used in the proof"; Proposition S91 uses the 44 vertices of P113_cert, '
                            'and the four extra vertices come from the 48 coupled parts treated in P113_bad'}
# Verifier obligations that together cover a row completely (all must be verified).
COVER = {'T18_univ': ['T18-F1', 'T18-F3'], 'T18_tables': ['T18-F2', 'T18-H1'],
         'T18_hull': ['T18-HULL', 'T18-H1', 'T18-H2', 'T18-X'], 'T18_unsafe': ['T18-U1', 'T18-U2'],
         'S5_cert': ['MAPK-1'], 'S5_thermo': ['MAPK-1'],
         'T5_mod': ['MOD-KERNEL', 'MOD-POLYTOPE', 'MOD-AFFINE', 'MOD-CLAMP'] + [f'MOD-{m}/{x}' for m in ('1site', '2site', '3site')
                                                                              for x in ('none', 'K')],
         'T5_conv': ['MOD-KERNEL', 'MOD-POLYTOPE', 'MOD-AFFINE', 'MOD-CLAMP'] + [f'MOD-{m}/{x}' for m in ('conv1', 'prime', 'convdual')
                                                                               for x in ('none', 'Ka', 'Kb', 'KaKb')]}
COVER.update({
    'P9': ['SH-LEMMA', 'SH-parallelP/none', 'SH-sibP/none'],
    'P9_scope': ['SH-LEMMA', 'SH-SCOPE'],
    'C174_clamped': ['SH-LEMMA', 'SH-sharedPdd/E1'],
    'P15_W7': ['SH-LEMMA', 'SH-sharedP31/none', 'SH-P31-PATTERNS', 'SH-QSQRT'],
})
COVER.update({
    'P144_dom': ['DOM-LEMMA', 'DOM-STEPS'],        # an analytic proof for all sizes; the 600-size checks are regression
    'C174_unsafe': ['SH-LEMMA', 'MAPK-UNSAFE'],
})
COVER.update({   # v2.8 (Phase C2): Lemmas S55-S57 from the kernel, independently of code/
    'L77': ['XFER-THEOREM', 'XFER-REGR', 'C3A-HULL', 'C3A-CHECK', 'C3B-GAUGE', 'C3B-CHECK', 'C3C-MONOMIALS', 'C3C-LETTERS',
            'C3D-CONE'],
    'L78': ['C3A-HULL', 'C3A-CHECK', 'C3C-MONOMIALS', 'C3C-LETTERS', 'C6-LEVELS'],
    'L79': ['C3A-HULL', 'C3A-CHECK', 'C3C-MONOMIALS', 'C3C-LETTERS', 'C6-PREFIX'],
})
COVER.update({   # v2.9 (Phase C3): Proposition S121 from the letter database, independently of code/
    'P143': ['C3A-HULL', 'C3A-CHECK', 'C3C-MONOMIALS', 'C3C-LETTERS', 'C3D-CONE', 'P143-SETUP', 'P143-gen', 'P143-j1n1',
             'P143-j1n2'],
})
# P143: the 3 x 108,288 (C2) cases on the K rows and, through the exact mirror of Lemma S72, the same number of (C3) cases
# on the P rows; premises from the paper's hand proofs: Lemma S78 and the box constants of Proposition S109, Lemma S99
# items 1-3, Lemma S108 for every length (checked for 2-4 tiers), Lemma S126.
COVER.update({   # v2.10: Proposition S122 from the kind-(d) tails of v2.9
    'P144': ['C3A-HULL', 'C3A-CHECK', 'C3C-MONOMIALS', 'C3C-LETTERS', 'C3D-CONE', 'P143-SETUP', 'P144-SETUP', 'P144-oddodd',
             'P144-oddeven', 'P144-evenodd', 'P144-eveneven', 'PREM-S108', 'DOM-LEMMA'],
})
COVER.update({   # v2.11: Proposition S123 (the top-tier family), with the parametrization proved for every length
    'P145_par': ['PREM-S108', 'PREM-TOP'],
    'P145_c2': ['C3A-HULL', 'C3A-CHECK', 'C3C-MONOMIALS', 'C3C-LETTERS', 'C3D-CONE', 'P145c2-SETUP', 'P145c2-gen',
                'P145c2-j1n1', 'P145c2-j1n2', 'PREM-S108', 'PREM-TOP'],
    'P145': ['C3A-HULL', 'C3A-CHECK', 'C3C-MONOMIALS', 'C3C-LETTERS', 'C3D-CONE', 'P145c2-SETUP', 'P145-SETUP', 'P145-oddodd',
             'P145-oddeven', 'P145-evenodd', 'P145-eveneven', 'PREM-S108', 'PREM-TOP', 'DOM-LEMMA'],
})
LET5 = ['C3A-HULL', 'C3A-CHECK', 'C3C-MONOMIALS', 'C3C-LETTERS', 'C3D-CONE']
COVER.update({   # v2.12: Proposition S124 (j = L - 4 and j = L - 3)
    'P146a_par': ['PREM-S108', 'PREM-TOP2'],
    'P146a': LET5 + ['P145c2-SETUP', 'P145c2-gen', 'P145c2-j1n1', 'P145c2-j1n2', 'P146a-SETUP', 'P146a-oddeven', 'P146a-evenodd',
                     'PREM-S108', 'PREM-TOP', 'PREM-TOP2', 'DOM-LEMMA'],
    'P146b_c2': LET5 + ['P146b_c2-SETUP'] + [f'P146b_c2-{f}-{m}' for f in ('top', 'j1') for m in ('gen', 'j1n1', 'j1n2')] + ['PREM-S99', 'PREM-SHORT'],
    'P146b_top': LET5 + ['P145c2-SETUP', 'P146b_top-SETUP', 'P146b_top-oddodd', 'P146b_top-eveneven', 'PREM-S99', 'PREM-SHORT', 'DOM-LEMMA'],
    'P146b_j1': LET5 + ['P146b_c2-SETUP', 'P146b_j1-SETUP', 'P146b_j1-oddodd', 'P146b_j1-eveneven', 'PREM-S99', 'PREM-SHORT', 'DOM-LEMMA'],
})
COVER.update({   # v2.13: (H1) for every length and the short paths
    'P81': ['H1-SETUP', 'H1-COMPARE'],
    'P80_mono': ['H1-SETUP', 'H1-COMPARE'],      # the remark's finite range (T = 4..9) is inside the every-T comparisons
    'T173': ['H1-SETUP', 'H1-SHORT'],
    # S112W and PREM-SIDED close premises (PREMISE_IDS.tsv), not rows
})
COVER.update({   # v2.14: the unified transport lemma and the exit generators (notes/TRANSPORT.md, notes/C157_D2.md)
    'L147': ['TR-S125'],
    'L149': ['TR-AFFINE', 'TR-S127', 'TR-BASE', 'TR-KAPPA'],
    'L150': ['TR-AFFINE', 'TR-S128', 'TR-BASE'],
    'L152': ['TR-AFFINE', 'TR-S130', 'TR-BASE'],
    'P156x': ['TR-AFFINE', 'TR-DXPLUS', 'TR-BASE', 'TR-PROPAGATE'],
    'C157_e': ['TR-S127', 'TR-BASE', 'TR-KAPPA', 'EXIT-SETUP', 'EXIT-CHARTS', 'EXIT-KINDE'],
    'C157_d2': ['TR-S127', 'TR-BASE', 'TR-KAPPA', 'EXIT-SETUP', 'EXIT-CHARTS', 'EXIT-KINDE', 'EXIT-D2'],
})
# v2.16 (notes/D1_G.md): the non-exit letters for every (path, j, s) of every length, by the generic configurations and the
# homogenized threshold-lemma charts. This replaces the archived runs: C157_d1 (604 base runs), C157_d1bnb (their split
# leaves: instances of the same configurations, now proved generically) and C157_cover (coverage of the splits and the base
# enumeration: replaced by the shape classes of every (path, j, s), NX-COVER, and the chart coverage, NX-COVERAGE).
_NX = ['TR-S127', 'TR-BASE', 'TR-KAPPA', 'TR-PROPAGATE', 'EXIT-SETUP', 'EXIT-CHARTS', 'EXIT-LASTEVEN', 'CH-SEG', 'CH-START',
       'CH-REGION', 'CH-ONES', 'NX-VALUE', 'NX-SIX', 'NX-COVER', 'NX-COVERAGE', 'NX-CHARTS', 'NX-REGIONS']
# v2.17 (notes/KIND_BC.md): kinds (b) and (c) for every (path, j, f) of every length, f the tier of the last non-carrier,
# in the exit configurations; the tight kind (c) parts by the value lemma with Delta = 0 on the homogenized charts. This
# replaces the archived runs of C157_b4, C157_btop, C157_cb3, C157_cb12, C157_cpre and the chart identities of
# ksp_transG.py (C157_charts: the forms are the exact Path and exitd quantities, EXIT-SETUP, EXIT-CHARTS, BC-CHARTS).
_BC = ['TR-S127', 'TR-S128', 'TR-S130', 'TR-BASE', 'TR-KAPPA', 'TR-PROPAGATE', 'EXIT-CHARTS', 'EXIT-LASTEVEN', 'BC-COLUMNS',
       'BC-COVER']
_BCC = _BC + ['CH-SEG', 'CH-START', 'CH-REGION', 'CH-ONES', 'NX-VALUE', 'NX-CHARTS', 'BC-SIXC', 'BC-VALUEC', 'BC-CHARTS',
              'BC-REGIONS']
COVER.update({'C157_b4': _BC + ['BC-KINDB'], 'C157_btop': _BC + ['BC-KINDB'], 'C157_cb3': _BCC, 'C157_cb12': _BCC,
              'C157_cpre': _BCC, 'C157_charts': ['EXIT-SETUP', 'EXIT-CHARTS', 'CH-SEG', 'CH-START', 'CH-REGION', 'CH-ONES',
                                                 'NX-COVERAGE', 'BC-CHARTS']})
# v2.20 (notes/RISE2.md): words rising at L - 2. P112_sym: Proposition S90 for every even T (replaces T = 4, ..., 10);
# P113_kp: (C2), (C3) for every K and P row of the class (a superset of the 24 rows of the row and of the 21,454 rows).
COVER.update({'P112_sym': ['R2-S89', 'R2-SUPPORT', 'R2-S90', 'PREM-S64'],
              'P113_kp': ['R2-S89', 'R2-KBOX6', 'R2-KP', 'BOX-STRUCT', 'BOX-UBOUND', 'BOX-K', 'BOX-GEN']})
# v2.21 (notes/U_PARTS.md): (C1) for every U part of the class except the 48 coupled ones, which have explicit witnesses
# of F < 0 (U-COUPLED) and stay with P113_bad. The paper's route (44 hull vertices, 3,789 cone placements, the last 125 parts)
# is replaced by a direct exact certificate for each of the 35,457 parts (a superset of the paper's 32,818; U-COVERAGE).
_UP = ['U-DIAG', 'U-REGION', 'U-PIECES', 'U-CERT', 'U-COVERAGE', 'U-COUPLED', 'PREM-SIDED', 'PREM-S64']
COVER.update({'P113_cert': _UP, 'P113_open': _UP})
# v2.22 (notes/COUPLED.md): the 48 coupled tails. Alive words (P113_bad) by the K/P term bound and a direct certificate;
# dead words (Proposition S92) by the chain bound DEAD-BELLMAN and direct certificates for the 48 U parts, which replace the
# 6 symmetric identities (P114_sym) and the 42 cone certificates (P114_cone) of the paper.
_CPL = ['CPL-CLASS', 'CPL-KTERM', 'CPL-REGION', 'CPL-ALIVE', 'CPL-DEAD', 'CPL-COVERAGE', 'DEAD-BELLMAN', 'U-DIAG', 'U-REGION', 'U-PIECES',
        'U-COUPLED', 'BOX-STRUCT', 'BOX-UBOUND', 'PREM-SIDED', 'PREM-S64']
COVER.update({'P113_bad': _CPL, 'P114_sym': _CPL, 'P114_cone': _CPL})
# v2.23 (notes/S88.md): the class rising at L - 1. All 1,178 K/P rows by the K/P term bound at the cut L - 2 (P105, the role of
# Proposition S83); the U parts (P103_verify) stay partial: 1,660 of 1,716 certified, 24 first-family parts need compensation,
# 32 vertex-type parts are open.
COVER.update({'P105': ['S88-KTERM', 'S88-LEVEL2', 'S88-KP', 'S88-COVERAGE', 'CPL-CLASS', 'BOX-UBOUND', 'BOX-STRUCT', 'U-REGION']})
# v2.24 (notes/SHORT.md): Proposition S150, the short paths (T = 2, 3 closed and open; one-tier open problems)
_SH = ['C3D-CONE', 'C3C-LETTERS', 'C6-LEVELS', 'C6-COVERAGE', 'H1-SETUP']
COVER.update({'P172_1': ['SHORT-ONE'] + _SH, 'P172_c2': ['SHORT-C2'] + _SH, 'P172_c3': ['SHORT-C3'] + _SH,
              'P172_o2': ['SHORT-O2'] + _SH, 'P172_o3': ['SHORT-O3'] + _SH})
# v2.25 (notes/S137.md): Proposition S137, closed words without a rise (every T): the 42 level-1 last generators at the cut
# L - 1. K/P rows by Lemma S136 (c) (the K term >= t_K1 - |t_c|), 22 U parts by (C1), 8 mixed generators by direct alive and dead
# certificates (dead chains of DEAD-BELLMAN ended at L - 1). Proposition S88 / S92 conclusions are not used.
COVER.update({'P159': ['S137-RULE', 'S136-BOXE', 'S137-KP', 'S137-UCERT', 'S137-COUPLED', 'S137-COVERAGE', 'DEAD-BELLMAN', 'U-DIAG',
                       'U-REGION', 'U-PIECES', 'PREM-SIDED', 'BOX-STRUCT', 'BOX-UBOUND', 'CPL-CLASS']})
# v2.25 (notes/S139.md): Lemma S138 and Proposition S139 (rise at tier 0). Point starts with h_0 <= F_0 (split ratios for
# 017, 018, 021, 022), the sided bounds propagated by every letter (no U-DIAG), Step 1 by certificates on the region at the
# cut L - 1, Step 3 (KP parts), and for the 56 pairs of last-175/181/247/255 alive and dead certificates; the dead support
# by the DEAD2 lemma for every direction (mixed signs included), C1/FC stops with their offset.
_S139 = ['S93-PROJ', 'S138-SIDED', 'S138-STARTS', 'S138-ALIVEKP', 'S139-COVERAGE', 'S137-RULE', 'U-REGION', 'C3D-CONE']
COVER.update({'L160': ['S139-STEP1', 'S139-SPECIAL'] + _S139, 'P161_13': ['S139-STEP1', 'S139-KPPART', 'S139-SPECIAL'] + _S139,
              'P161_2': ['S139-DEAD2', 'S139-SPECIAL', 'CPL-REGION'] + _S139, 'P161_2x': ['S139-DEAD2', 'S139-SPECIAL', 'CPL-REGION'] + _S139,
              'P161': ['S139-DEAD2', 'S139-STEP1', 'S139-KPPART', 'S139-SPECIAL', 'CPL-REGION'] + _S139})
# v2.25 (notes/S140.md): Proposition S140, open start with a three-variable first letter (all 106 starts x 33 last generators).
COVER.update({'L115': ['S93-PROJ']})
# v2.26 (notes/LETTERS.md): Lemmas S61, S62, S72 from the database (verify_letters.py)
COVER.update({'L163a': ['S141-HULL', 'S141-WBOUND'], 'L163b': ['S141-ROWS', 'S141-WBOUND'],
              'L165': ['S143-CHAIN', 'S146-ROWS', 'S146-E', 'S141-WBOUND'], 'L168_0': ['S146-OCT', 'S141-WBOUND'],
              'L168_a': ['S146-OCT', 'S146-E', 'S141-WBOUND']})
# v2.27 (notes/EXTBOUND.md, notes/S144_S147.md): the threshold bound of the extended path; Propositions S144, S145, S147
_RISE = ['S141-WBOUND', 'EXT-BOUND', 'S146-OCT', 'S146-ROWS', 'S146-E', 'S143-CHAIN', 'S140-LETTERS', 'C3D-CONE']
COVER.update({'P167': ['S145-DEAD'] + _RISE, 'P169a_0': ['S147-LIVE'] + _RISE, 'P169a_1': ['S147-LIVE'] + _RISE,
              'P169b_0': ['S147-KP'] + _RISE, 'P169b_1': ['S147-KP'] + _RISE,
              'P166': ['S144-FINAL', 'S144-B0', 'S145-DEAD', 'S147-LIVE'] + _RISE})
# v2.29 (FINAL_AUDIT, Priority G): main-text obligations outside Theorem S151 with an existing independent check
COVER.update({'L6_split': ['COMP-L8', 'MOD-CLAMP'], 'S5_switch': ['MAPK-1']})
# v2.28 (notes/VERTEX.md, notes/FIRSTFAM.md): Theorem S88 completed by verify_vertex.py and verify_firstfam.py
_S88NEW = ['S88-UCERT', 'VX-TABLE', 'VX-CHAIN', 'VX-SLICES', 'VX-CERT']
COVER.update({'P103_verify': _S88NEW, 'P103_sym': ['VX-S81', 'S88-UCERT'], 'P103_sym2': ['VX-S81', 'S88-UCERT'],
              'T106': ['FF-MAP', 'FF-CLASS', 'FF-DOM', 'FF-QFORMS', 'FF-CERT', 'S88-UCERT', 'S88-KP', 'S88-KTERM', 'VX-CERT']})
_S88P = [('sided bounds of h_{j-1} (PREM-SIDED) and the exact recursion of Lemma S64', 'PROVED (SIDED, PREM-S64)'),
         ('Theorem 25 forms valid for W >= W* (Q_tau, z >= beta_tau, the extra last form of even T)', 'PROVED (S113-WSTAR, U-REGION, CPL-REGION)'),
         ('letters are nonnegative combinations of the generators (Lemma S55)', 'PROVED (C3D-CONE)')]
# v2.27 (notes/BOUNCE.md): Lemma S95, Propositions S96, S97 (the bounce class), verify_bounce.py
COVER.update({'L117': ['S94-EMPTY', 'S95-IDS'], 'P118': ['S96-FL', 'S96-SUPPORT', 'S96-FIRST', 'S95-IDS', 'S137-RULE'],
              'P119': ['S97-FR', 'S97-CHAIN', 'S95-IDS', 'S137-RULE']})
COVER.update({'L83': ['S61-LEVEL1'], 'L84': ['S62-LEVEL2', 'S93-PROJ'], 'L94': ['S72-MIRROR']})          # Lemma S93 (level 2 is level 1 projected), all 28 letters (verify_s139.py PROJ)
COVER.update({'P162': ['S140-LETTERS', 'S140-BOUND', 'S140-VALUES', 'S93-PROJ', 'C3D-CONE']})
COVER.update({'C157_d1': _NX, 'C157_d1bnb': _NX,
              'C157_cover': ['TR-PROPAGATE', 'EXIT-SETUP', 'EXIT-CHARTS', 'EXIT-D2', 'CH-SEG', 'CH-START', 'CH-REGION', 'CH-ONES',
                             'NX-COVER', 'NX-COVERAGE', 'NX-REGIONS', 'NX-SIX']})
# P146a: (C2)/(C3) are cases of P145_c2 (the two-tier similarity is a vertex of its family at M = 0, PREM-TOP2).
# P145_c2: 3 x 387,072 (C2) cases on the K rows (theta_{L-1} exact) and, through the mirror of Lemma S72 (used once), the
# same number of (C3) cases on the P rows. P145: 4 x 19,920 representative (C1) cases standing for 4 x 39,840 cases.
# Analytic premises of the independently verified computational rows (written to PREMISES.tsv): the computational
# content is independent; these hand proofs of the paper are not (yet) independently checked.
PREMISES = {
    'P143': [('Lemma S108, every length', 'PROVED (notes/SIMILARITY_LEMMA.md, verify_premises.py)'),
             ('Lemma S78 and the box constants of Proposition S109', 'HAND PROOF (paper)'),
             ('Lemma S99 items 1-3 (KP box, rho bound)', 'HAND PROOF (paper)'),
             ('Lemma S126 (alternating words are the core)', 'HAND PROOF (paper)')],
    'P144': [('Lemma S108, every length; the (E, F) family', 'PROVED (notes/SIMILARITY_LEMMA.md, verify_premises.py)'),
             ('Bj = beta_j, Bj1x = beta_{j+1}, W_i + 1 > beta_i', 'PROVED (notes/DOMAIN_LEMMA.md, notes/P144_CORE_D1.md)'),
             ('K3 = beta_L (odd T), K3 <= beta - 1 (even T)', 'PROVED from the last forms of Lemma S112 (notes/P144_CORE_D1.md)'),
             ('last-form coefficients and W* + 1 >= beta_L, beta - 1 (Lemma S112, Proposition S113)', 'HAND PROOF (paper); regression'),
             ('sided bounds of h_{j-1} (Lemmas S64, S68, Proposition S92 step 2)', 'HAND PROOF (paper)'),
             ('prefix chain X\' = X^_j, Z\' = Z^_j', 'PROVED (notes/DOMAIN_LEMMA.md step 2)'),
             ('theta and rho bounds (Lemma S99, Proposition S114)', 'HAND PROOF (paper)'),
             ('(C1) as the U-part condition (Lemma S78)', 'HAND PROOF (paper)')],
    'P145_par': [('Lemma S108, every length', 'PROVED (notes/SIMILARITY_LEMMA.md, verify_premises.py)'),
                 ('S1 family (E, F) for >= 3 tiers; whole word P = (m + 1) P1, p = (m + 1) p1 + [L - 1 - j odd] m',
                  'PROVED (notes/TOP_PARAMETRIZATION.md, verify_premises.py TOP)')],
    'P145_c2': [('Lemma S108, every length; the S1 family', 'PROVED (notes/SIMILARITY_LEMMA.md, notes/TOP_PARAMETRIZATION.md)'),
                ('Lemma S126 (similarity polytope)', 'PROVED (notes/S126_POLYTOPE.md, verify_premises.py S126)'),
                ('theta_{L-1} = (n_L + 1)/(W - n_L + 1) exactly (Proposition S123)', 'HAND PROOF (paper)'),
                ('Lemma S78 and the box constants of Proposition S109', 'HAND PROOF (paper)'),
                ('Lemma S99 (d): the generator formula', 'PROVED (verify_boxes.py GEN); formula = letter blocks checked (P145c2-SETUP)')],
    'P145': [('Lemma S108, every length; the S1 family; whole word (P, p)', 'PROVED (notes/TOP_PARAMETRIZATION.md)'),
             ('Bj = beta_j, BL1x = beta_{L-1}, W_i + 1 > beta_i', 'PROVED (notes/DOMAIN_LEMMA.md, notes/P145_CORE_T1.md)'),
             ('K3 = beta_L (odd T), K3 <= beta - 1 (even T)', 'PROVED from the last forms of Lemma S112 (notes/P145_CORE_T1.md)'),
             ('delta - beta <= n_L X_{L-1} (even T)', 'PROVED (notes/S112_INEQUALITY.md, verify_premises.py S112)'),
             ('last-form coefficients and W* + 1 >= beta_L, beta - 1 (Lemma S112, Proposition S113)', 'HAND PROOF (paper); regression'),
             ('prefix relaxation (Zt, D): containment of the region', 'PROVED (notes/TOP_PARAMETRIZATION.md section 4)'),
             ('sided bounds of h_{j-1} (Lemmas S64, S68, Proposition S92 step 2)', 'HAND PROOF (paper)'),
             ('theta_{L-1} exact (Proposition S123)', 'HAND PROOF (paper)'),
             ('(C1) as the U-part condition (Lemma S78)', 'HAND PROOF (paper)')],
}
_P146_COMMON = [('Lemma S99 item 1 (theta, rho box) for every length', 'PROVED (notes/S99_BOX.md, verify_premises.py S99)'),
                ('Lemma S99: the generator list (a)-(d)', 'HAND PROOF (paper)'),
                ('W* + 1 >= beta_i for the forms used (Theorem 25, Proposition S113)', 'HAND PROOF (paper)'),
                ('sided bounds of h_{j-1} (Lemmas S64, S68, Proposition S92 step 2)', 'HAND PROOF (paper); S64 step PROVED (notes/S64_STEP.md)'),
                ('Lemma S78 and the box constants of Proposition S109', 'HAND PROOF (paper)')]
PREMISES.update({
    'P146a_par': [('S1 of two tiers: e1 = 0, P1\'\' = n_{j+2} + 1 (Lemma S108, k = 1)', 'PROVED (notes/P146_SHORT.md, verify_premises.py TOP2)')],
    'P146a': [('(C2)/(C3) inside P145_c2 (vertex p = plo at M = 0)', 'PROVED (notes/P146_SHORT.md, TOP2)'),
              ('Bj = beta_j, BL1x = beta_{L-1}', 'PROVED (notes/DOMAIN_LEMMA.md)'),
              ('prefix relaxation (Zt, D)', 'PROVED (containment)')] + _P146_COMMON,
    'P146b_c2': [('one-tier similarities exact (Lemma S108, k = 1)', 'PROVED (notes/P146_SHORT.md)'),
                 ('tier-(j + 1) generators = letter blocks (Lemma S99 (d))', 'CHECKED (P146b_c2-SETUP)')] + _P146_COMMON,
    'P146b_top': [('regions Bj, Bj1x, BL1x = rule forms', 'PROVED (notes/DOMAIN_LEMMA.md; SHORT regression)'),
                  ('prefix relaxation (Zt, D)', 'PROVED (containment)')] + _P146_COMMON,
    'P146b_j1': [('regions Bj, Bj1x, BL1x = rule forms', 'PROVED (notes/DOMAIN_LEMMA.md; SHORT regression)'),
                 ('prefix relaxation (Zt, D)', 'PROVED (containment)'),
                 ('the exact test for rho >= rho_bar: E1 >= 0 and E0 >= 0', 'PROVED (notes/P146_SHORT.md)')] + _P146_COMMON,
})
for _r in ('P145', 'P145_c2'):
    PREMISES[_r] = [(k, 'PROVED (notes/S99_BOX.md: theta_{L-1} is the box value of Lemma S99 item 1)') if k.startswith('theta_{L-1}') else (k, v)
                    for k, v in PREMISES[_r]]
_TR = [('sided bounds of h_{j-1} (the level-1 U ratios of Lemma S125)', 'PROVED'),
       ('Lemma S78 and the box constants of Proposition S109 (Lemma S101: gamma, theta)', 'HAND PROOF (paper)')]
_EX = [('Lemma S99 item 1 (theta box; theta_s <= 1 checked on the domain)', 'PROVED'),
       ('Lemma S99: the generator list (a)-(e)', 'HAND PROOF (paper)'),
       ('W* + 1 >= beta_i for the forms used (beta_s)', 'PROVED')]
PREMISES.update({'L147': _TR, 'L149': _TR, 'L150': _TR, 'L152': _TR, 'P156x': _TR,
                 'C157_e': _TR + _EX, 'C157_d2': _TR + _EX})
_EXD1 = [_EX[0], _EX[1], ('W* + 1 >= beta_i for the forms used (beta_s, beta_h, beta_j, beta_{j+1}, beta_0, beta_last, beta_main)',
                          'PROVED (S134_domains, EXIT-LASTEVEN)')]
PREMISES.update({'C157_d1': _TR + _EXD1, 'C157_d1bnb': _TR + _EXD1, 'C157_cover': _TR + _EXD1})
PREMISES.update({r: _TR + _EXD1 for r in ('C157_b4', 'C157_btop', 'C157_cb3', 'C157_cb12', 'C157_cpre', 'C157_charts')})
_R2 = [('W* + 1 >= beta_i for the forms used (beta_{L-1}; Q_L(W) >= 0 for W >= W*)', 'PROVED (S113-WSTAR)')]
PREMISES.update({'P112_sym': _R2, 'P113_kp': _R2 + [_TR[1], _EX[1]]})
_UPR = [('W* + 1 >= beta_i for beta_{L-1}, beta_{L-2}, beta_0 (rule forms) and the last form of each parity', 'PROVED (S113-WSTAR, S112-S113-LAST)'),
        ('Q_k(W) >= 0 for W >= W* (W* the largest root of the Theorem 25 forms)', 'PROVED (definition of W*, Theorem 25 forms = lib/h1, domains.rule; U-REGION)'),
        ('sided bounds of h_{L-3} and h(+-(1, 1)) <= Pi - 1', 'PROVED (PREM-SIDED, U-DIAG)')]
PREMISES.update({'P113_cert': _UPR, 'P113_open': _UPR})
_CPR = _UPR + [('|y_t| <= 2 Pi_{t+1} - 2 for the U ratios (Lemma S69 (i))', 'PROVED (BOX-UBOUND)'),
               ('level-1 dynamics of the letters (K, P parts, carriers)', 'PROVED (BOX-STRUCT, CPL-CLASS)')]
PREMISES.update({k_: _S88P for k_ in ('P103_verify', 'P103_sym', 'P103_sym2', 'T106')})
PREMISES.update({'P113_bad': _CPR, 'P114_sym': _CPR, 'P114_cone': _CPR})
_SHP = [('Theorem S47 (the law for T = 2: W* = max(a, r))', 'PROVED by hand in the paper (no computational obligation); its forms equal lib/h1 (SHORT-C2)'),
        ('W* is the largest root of the forms of the law (T >= 3), beta >= delta', 'PROVED (H1-SETUP; checked in verify_short.py)'),
        ('every letter is a nonnegative combination of the generators for W >= 2n - 1 (Lemma S55)', 'PROVED (C3D-CONE)')]
PREMISES.update({k: _SHP for k in ('P172_1', 'P172_c2', 'P172_c3', 'P172_o2', 'P172_o3')})
PREMISES.update({'P105': [('W* + 1 >= beta_{L-1} and Q_k >= 0 above the largest roots (Theorem 25 forms)', 'PROVED (S113-WSTAR, definition of W*; U-REGION)'),
                          ('|y_t| <= 2 Pi_{t+1} - 2 (Lemma S69 (i))', 'PROVED (BOX-UBOUND)'),
                          ('level-1 dynamics of the letters', 'PROVED (BOX-STRUCT, CPL-CLASS)')]})
_S139P = [('W* + 1 > beta_i (rule forms; W >= 3 n_t, beta_i >= 3 n_i Pi_{i-1} M_i)', 'PROVED (S113-WSTAR, S137-RULE)'),
          ('the region of lib/uparts.py (cut L - 3) and the tau variables of lib/deadparts.py', 'PROVED (U-REGION, CPL-REGION)'),
          ('first and last letters are nonnegative combinations of the generators (Lemma S55)', 'PROVED (C3D-CONE)'),
          ('words with a bounce (Theorem S98)', 'separate obligation (not used here: the words of S139 have no bounce)')]
_S141P = [('W* + 1 > beta_i of the extended path (n\', n_0, ..., n_L)', 'PROVED (S113-WSTAR)'),
          ('W* + 1 >= n_L X_{L-1} of the extended path (Lemma S112)', 'PROVED (S112-S113-LAST)'),
          ('first letters are nonnegative combinations of the generators (Lemma S55)', 'PROVED (C3D-CONE)')]
PREMISES.update({k: _S141P for k in ('L163a', 'L163b', 'L165', 'L168_0', 'L168_a')})
PREMISES.update({k: _S141P for k in ('P166', 'P167', 'P169a_0', 'P169a_1', 'P169b_0', 'P169b_1')})
_BOUNCEP = [('W* + 1 > beta_j (rule forms), beta_j >= 3 n_j Pi M_j, W >= 12 n_0 - 1 at tier 0', 'PROVED (S113-WSTAR, S137-RULE, S138-STARTS)'),
             ('first, rise and last letters are nonnegative combinations of the generators (Lemma S55); domination and the identities of S95 (a) pass to such combinations', 'PROVED (C3D-CONE)')]
PREMISES.update({k: _BOUNCEP for k in ('L117', 'P118', 'P119')})
PREMISES.update({'P162': [('W* + 1 > beta_i for the extended path (n\', n_0, ..., n_L)', 'PROVED (S113-WSTAR)'),
                          ('words with a bounce (Theorem S98); the open start enters at the level-0 state (Lemma S57)', 'separate obligations / statement of the class'),
                          ('first and last letters are nonnegative combinations of the generators (Lemma S55)', 'PROVED (C3D-CONE)')]})
PREMISES.update({k: _S139P for k in ('L160', 'P161', 'P161_13', 'P161_2', 'P161_2x')})
PREMISES.update({'P159': [('W* + 1 > beta_i (rule forms of Theorem 25)', 'PROVED (S113-WSTAR; S137-RULE gives W >= 3 n_t and W >= n_s (2 Pi + 1))'),
                          ('|y_1| + |y_2| <= 2 Pi - 1 at an entry (U-DIAG at M = m)', 'PROVED (U-DIAG, PREM-SIDED)'),
                          ('level-1 dynamics of the letters (K rows, carriers)', 'PROVED (BOX-STRUCT, CPL-CLASS)')]})
PREMISES['P143'][3] = ('Lemma S126 (alternating words are the core)', 'PROVED (notes/S126_POLYTOPE.md, verify_premises.py S126)')
PREMISES['P144'][3] = ('last-form coefficients and W* + 1 >= beta_L, beta - 1 (Lemma S112, Proposition S113)',
                       'HAND PROOF (paper); delta - beta <= n_L X_{L-1} PROVED (notes/S112_INEQUALITY.md)')
# L77: the vertex letters (79 + 728 + 271) and the 686 certificates; the domain part of Lemma S55 (max W_i >= 2n_t - 1) is
# DOM-LEMMA (P144_dom). L78: the four sign statements of Lemma S56 and the upper block {final, (1,1,0;1,1,0)} that its
# level-3 consequence needs (manuscript corrected in v2.8). L79: the 727 columns of Lemma S57.
# P9, C174_clamped, P15_W7 (v2.6): as for T5_mod and T5_conv below, the vertex test proves (I) with coefficients that are
# functions of the rates; the original programs prove the stronger statement in flux rays.
# T5_mod and T5_conv: the original programs test the coefficients after expanding the rates in flux rays (a stronger,
# sufficient test); the kernel verifier proves the property that Lemmas 8-10 use, (I) with coefficients that are
# functions of the rates, nonnegative at every steady state.
OK = ('INDEPENDENT_CERTIFICATE_VERIFIED', 'INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED', 'ANALYTIC_PROOF')
# Analytic steps of the paper with an independent structural check (not rows of checks.tsv; listed, not counted).
ANALYTIC = [('Thm7_composition', 'Thm 7: Lemmas 8-10, the invariant (I) and the forest induction (proved in Section 3)',
             ['COMP-L8', 'COMP-L9', 'COMP-L10', 'COMP-FOREST', 'COMP-DIRECT', 'COMP-MOD2']),
            ('Cor26_composition', 'Cor 26 safe side: Theorem 12 applied to the KKK cycle and the shared-phosphatase pair module',
             ['MAPK-T12', 'SH-sharedPdd/none', 'SH-sharedPdd/E1', 'MOD-1site/none', 'MOD-1site/K', 'MOD-W']),
            ('S134_domains', 'Prop S134 text (v2.14): beta_s alone does not suffice for the non-exit test; the archived runs use every rule form',
             ['EXIT-DOMAIN']),
            ('S134_threshold', 'threshold lemma (v2.15): W* + 1 >= (n_L + 1) Z\' + 2 (n_j + 1) X_{j-1} for every length (notes/WLEMMA.md)',
             ['CH-SEG', 'CH-START', 'CH-REGION', 'CH-ONES', 'CH-PREFIX', 'WL-AFFINE', 'WL-REGIONS', 'EXIT-LASTEVEN']),
            ('S78_S99_premises', 'premises S78-S109 and S99-GENERATORS (v2.18): Lemma S78, box constants, regions of Proposition S109, decoupled criterion, generator list of Lemma S99 (notes/S78_BOX.md)',
             ['BOX-STRUCT', 'BOX-UBOUND', 'BOX-K', 'BOX-CONST', 'BOX-REGIONS', 'BOX-GEN']),
            ('S135_chain', 'Corollary S135 and Proposition S134 (v2.19): the linear chain generators -> core + box slack -> decoupled criterion (notes/S135_CHAIN.md); rows C157_*, P143-P146, L147-L152, P156x',
             ['BOX-GEN', 'PREM-S99', 'PREM-S126', 'TR-S127', 'TR-S128', 'TR-S130', 'TR-S133', 'TR-BASE', 'TR-KAPPA', 'TR-PROPAGATE', 'TR-S125',
              'BOX-STRUCT', 'BOX-K', 'BOX-CONST', 'BOX-REGIONS', 'PREM-S64', 'PREM-SIDED', 'NX-REGIONS', 'BC-REGIONS', 'EXIT-D2', 'EXIT-KINDE']),
            ('S88_route', 'Theorem S88 (v2.28): every tail of the class rising at L - 1 is nonnegative against every single-variable prefix: '
             'U parts outside the first family by (C1) (1,444 by S88-UCERT, 32 by the exact chain decomposition), K/P rows by S88-KP, '
             'the 240 first-family tails: 216 direct, 24 by alive compensation and the dead chain bound (notes/S88.md, VERTEX.md, FIRSTFAM.md)',
             ['S88-KTERM', 'S88-LEVEL2', 'S88-KP', 'S88-UCERT', 'S88-COVERAGE', 'VX-TABLE', 'VX-CHAIN', 'VX-SLICES', 'VX-CERT',
              'FF-CLASS', 'FF-DOM', 'FF-QFORMS', 'FF-MAP', 'FF-CERT', 'U-DIAG', 'U-REGION', 'CPL-REGION', 'PREM-SIDED', 'PREM-S64']),
            ('S90_S92_chain', 'Propositions S89-S92 (v2.22): every tail of the class rising at L - 2 is nonnegative against every single-variable prefix; '
             'non-coupled U parts by (C1) with the K/P rows by (C2)/(C3) (decoupled criterion), the 48 coupled tails by alive compensation and '
             'the dead chain bound; prefixes classified by the top non-carrier letter (notes/COUPLED.md, notes/U_PARTS.md, notes/RISE2.md)',
             ['R2-S89', 'R2-SUPPORT', 'R2-S90', 'R2-KBOX6', 'R2-KP', 'U-DIAG', 'U-REGION', 'U-PIECES', 'U-CERT', 'U-COVERAGE', 'U-COUPLED',
              'CPL-CLASS', 'CPL-KTERM', 'CPL-REGION', 'CPL-ALIVE', 'CPL-DEAD', 'CPL-COVERAGE', 'DEAD-BELLMAN', 'BOX-STRUCT', 'BOX-UBOUND',
              'PREM-SIDED', 'PREM-S64'])]
RANK = ['NO_ACCEPTED_LOG', 'ORIGINAL_LOG_ONLY', 'RERUN_OUTPUT_ONLY', 'RERUN_VERIFIED', 'INDEPENDENT_VERIFIED']
END = re.compile(r'^#@ end exit=(\S+) verdict=(\S+) seconds=(\S+) stamp=(\S+)$', re.M)



# v2.13: premises normalized to proof obligations (premise_id), so that a premise proved once updates every row using it
CANON = [   # (substring, id, status or None to keep the row's own status)
    ('generator list', 'S99-GENERATORS', 'PROVED for every length: the list (a)-(e) of Lemma S99 from the level-2 letter blocks (notes/S78_BOX.md, verify_boxes.py GEN)'),
    ('Lemma S99 item 1', 'S99-BOX', 'PROVED (notes/S99_BOX.md, verify_premises.py S99)'),
    ('Lemma S99 items 1-3', 'S99-BOX', 'PROVED (notes/S99_BOX.md; items 2-3 = Lemma S62 blocks, checked)'),
    ('theta and rho bounds', 'S99-BOX', 'PROVED (notes/S99_BOX.md)'),
    ('theta_{L-1}', 'S99-BOX', 'PROVED (notes/S99_BOX.md: the box value at the cut L - 1)'),
    ('sided bounds of h_{j-1}', 'SIDED', 'PROVED for every t from Lemma S64 (notes/SIDED_BOUNDS.md, notes/S64_STEP.md, verify_premises.py SIDED)'),
    ('Lemma S78 and the box constants', 'S78-S109', 'PROVED for every length: Lemma S78 (rational theta), gamma <= 2/W, theta <= 3 Pi_j/W, the transport box, the regions of Proposition S109 (notes/S78_BOX.md, verify_boxes.py)'),
    ('(C1) as the U-part condition', 'S78-S109', 'PROVED: the decoupled criterion from the level-1 letter blocks (verify_boxes.py STRUCT)'),
    ('W* + 1 >= beta_i', 'S113-WSTAR', 'PROVED for every length: internal forms W_i + 1 > beta_i (notes/DOMAIN_LEMMA.md), last forms (notes/H1_S59.md section 5, verify_h1.py S112W)'),
    ('last-form coefficients', 'S112-S113-LAST', 'W* + 1 >= beta_L (odd T), >= n_L X_{L-1} (even T) PROVED for every length (verify_h1.py S112W), and >= beta_main for even T since beta_main > delta_main (v2.14, verify_exit.py LASTEVEN); the forms are those of Theorem 25 (attainment: Theorem S53, paper)'),
    ('delta - beta', 'S112-INEQ', None),
    ('Lemma S126', 'S126', 'PROVED (notes/S126_POLYTOPE.md)'),
    ('Lemma S108', 'S108', None),
    ('Bj = beta_j', 'DOMAIN', None),
    ('regions Bj, Bj1x, BL1x', 'DOMAIN', None),
    ('K3 = beta_L', 'K3', None),
    ('prefix relaxation', 'PREFIX-RELAX', 'PROVED (containment, notes/TOP_PARAMETRIZATION.md section 4)'),
    ('prefix chain', 'DOMAIN', None),
]


def canon_premise(pre, ps):
    for key, pid, st in CANON:
        if key in pre:
            return pid, (st or ps)
    return 'ROW-SPECIFIC', ps

def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def read_log(path):
    """(recorded command or None, output without the command and end lines, end record or None)."""
    t = open(path, errors='replace').read()
    cmd = None
    if t.startswith('$ '):
        first, _, t = t.partition('\n')
        cmd = first[2:].strip()
    m = END.search(t)
    end = m.groups() if m else None
    body = END.sub('', t)
    return cmd, body, end


def report_verdicts(folder):
    v = {}
    for f in glob.glob(os.path.join(folder, 'report*.md')):
        for line in open(f):
            c = [x.strip() for x in line.strip().strip('|').split('|')]
            if len(c) >= 3 and c[2] in ('PASS', 'FAIL'):
                v[c[0]] = c[2]
    return v


def segment(body, start, stop):
    if start != '-':
        m = re.search(start, body, re.M)
        if not m:
            return None
        body = body[m.end():]
    if stop != '-':
        m = re.search(stop, body, re.M)
        if m:
            body = body[:m.start()]
    return body


def check_log(path, want_cmd, pattern, row_id, start='-', stop='-'):
    """Evaluate one log. Returns (accepted, kind, cmd_state, exit_state, reason)."""
    rel = os.path.relpath(path, HERE)
    kind = 'ORIGINAL_LOG' if '/original_runs/' in '/' + rel else 'RERUN'
    if not os.path.isfile(path):
        return False, kind, '', '', 'log missing'
    cmd, body, end = read_log(path)
    if cmd is not None and want_cmd != '-' and cmd != want_cmd:
        return False, kind, 'different command', '', 'the log records another command'
    cmd_state = 'recorded' if cmd is not None else 'not recorded'
    if end is not None and (end[0] != '0' or end[1] != 'PASS'):
        return False, kind, cmd_state, f'exit {end[0]}', 'the end line records a failure or timeout'
    seg = segment(body, start, stop)
    if seg is None:
        return False, kind, cmd_state, '', 'segment start not found'
    if not seg.strip():
        return False, kind, cmd_state, '', 'no output (start line only)'
    if not RP.expect_ok(pattern, seg):
        return False, kind, cmd_state, '', 'output does not satisfy the pattern (partial, interrupted or failed run)'
    rep = report_verdicts(os.path.dirname(path)).get(row_id)
    if rep == 'FAIL':
        return False, kind, cmd_state, 'FAIL in report', 'the report of the run gives FAIL'
    exit_state = 'recorded 0' if end is not None or rep == 'PASS' else 'not recorded'
    return True, kind, cmd_state, exit_state, ''


def level(kind, cmd_state, exit_state):
    if kind == 'ORIGINAL_LOG':
        return 'ORIGINAL_LOG_ONLY'
    return 'RERUN_VERIFIED' if cmd_state == 'recorded' and exit_state == 'recorded 0' else 'RERUN_OUTPUT_ONLY'


def run_evidence(rdir=R_):
    """Verifier obligations from the last complete, unaltered run of verify.py --certificates (else none)."""
    out = os.path.join(rdir, 'out')
    runf = os.path.join(out, 'RUN.json')
    if not os.path.isfile(runf):
        return {}, 'no review/out/RUN.json: verifiers not run'
    run = json.load(open(runf))
    man = json.load(open(os.path.join(rdir, 'VERIFIERS.json')))
    cur = {v['script']: v['sha256']['verifiers/' + v['script']] for v in man['verifiers']}
    if not run.get('complete'):
        return {}, 'the last verifier run was not complete'
    if {v['script']: v['sha256'] for v in run['verifiers']} != cur:
        return {}, 'the last verifier run used other verifier versions than VERIFIERS.json'
    res = {}
    for v in run['verifiers']:
        if v['verdict'] != 'PASS':
            return {}, f'{v["script"]} failed in the last run'
        for rel, h in v['outputs'].items():
            p = os.path.join(rdir, rel)
            if not os.path.isfile(p) or sha(p) != h:
                return {}, f'{rel} changed after the verifier run'
            if os.path.basename(p).startswith('ledger_'):
                for e in json.load(open(p)):
                    res[e['id']] = (e['status'], e['what'], f'{v["script"]} ({run["started"]})')
    return res, f'verifier run of {run["started"]}'


def build(parts_file=os.path.join(R_, 'RUN_PARTS.tsv'), rdir=R_):
    rows = RP.load()
    byid = {r['id']: r for r in rows}
    pm = {r['id']: r for r in csv.DictReader(io.StringIO(open(os.path.join(R_, 'PROOF_MAP.tsv')).read()), delimiter='\t')}
    parts = {}
    for r in csv.DictReader((l for l in open(parts_file) if not l.startswith('#')), delimiter='\t'):
        parts.setdefault(r['row'], []).append(r)
    logs = {}
    for f in sorted(glob.glob(os.path.join(HERE, 'reference_logs', 'release_check*', '**', '*.log'), recursive=True)):
        logs.setdefault(os.path.basename(f)[:-4], []).append(f)
    indep, indep_note = run_evidence(rdir)
    ev, obl = [], []
    for r in rows:
        i = r['id']
        kind = pm[i]['kind']
        cands = []   # (level, evidence index)
        # single logs named after the row (rows listed in RUN_PARTS.tsv are judged by their parts only)
        for f in ([] if i in parts else logs.get(i, [])):
            ok, k, cs, es, why = check_log(f, r['command'], r['expect'], i)
            lv = level(k, cs, es) if ok else 'REJECTED'
            ev.append([i, k.lower().replace('_', ' ') + ' of the original programs', lv,
                       os.path.relpath(f, HERE), f'command {cs or "-"}; exit status {es or "-"}' + (f'; {why}' if why else '')])
            if ok:
                cands.append(lv)
        if i in parts:
            lvls, bad, sums, detail = [], [], {}, []
            for p in parts[i]:
                f = os.path.join(HERE, p['log'])
                ok, k, cs, es, why = check_log(f, p['command'], p['pattern'], i, p['seg_start'], p['seg_end'])
                if ok and p['sum']:
                    g, rx = p['sum'].split(':', 1)
                    m = re.search(rx, segment(read_log(f)[1], p['seg_start'], p['seg_end']), re.M)
                    sums.setdefault(g, [0, int(p['total'])])[0] += int(m.group(1))
                lvls.append(level(k, cs, es) if ok else 'REJECTED')
                if not ok:
                    bad.append(f'{p["part"]}: {why}')
            keys = [(p['log'], p['seg_start']) for p in parts[i]]
            if len(set(keys)) != len(keys) or len({p['part'] for p in parts[i]}) != len(parts[i]):
                bad.append('a log segment or a part name is listed twice')
            for g, (s, t) in sums.items():
                if s != t:
                    bad.append(f'class {g}: chunks add up to {s}, not {t}')
            lv = 'REJECTED' if bad else min(lvls, key=RANK.index)
            kinds = sorted({p['log'].split('/')[1] for p in parts[i]})
            ev.append([i, f'{len(parts[i])} logs of parts (RUN_PARTS.tsv)', lv, ', '.join(kinds),
                       '; '.join(bad) if bad else 'every part passes' + (f'; chunk sums {sorted(sums)} complete' if sums else '')])
            if not bad:
                cands.append(lv)
        # independent verifiers
        cover = COVER.get(i, [])
        for o in cover:
            st, what, src = indep.get(o, ('NOT_RUN', '', indep_note))
            ev.append([i, f'independent verifier obligation {o}', st, src, what])
        if cover and all(o in indep and indep[o][0] in OK for o in cover):
            cands.append('INDEPENDENT_VERIFIED')
        best = max(cands, key=RANK.index) if cands else 'NO_ACCEPTED_LOG'
        role = ('cross-check of ' + CROSS_CHECKS[i]) if i in CROSS_CHECKS else (
            'diagnostic (not used in the proof)' if i in DIAGNOSTIC else (
            'history (its results were removed from the paper)' if i in HISTORY else ('needed' if kind == 'proof' else kind)))
        obl.append([i, kind, role, r['results'], ','.join(r['needs']) or '-', best if role == 'needed' else best + ' (not a proof obligation)'])
    for i, what, cover in ANALYTIC:
        for o in cover:
            st, w, src = indep.get(o, ('NOT_RUN', '', indep_note))
            ev.append([i, f'independent verifier obligation {o}', st, src, w])
        ok = all(o in indep and indep[o][0] in OK for o in cover)
        tag = ('ANALYTIC_PROOF (paper) + FINITE_INSTANCE_CHECKS (not a certification of the general induction)'
               if i == 'Thm7_composition' else 'ANALYTIC_PROOF (paper) + HYPOTHESES AND CERTIFICATES VERIFIED INDEPENDENTLY')
        obl.append([i, 'analytic', 'proved in the paper (not counted)', what, '-', tag if ok else 'ANALYTIC_PROOF (paper)'])
    return obl, ev, indep_note


ABBR = {'Thm': 'Theorem', 'Thms': 'Theorem', 'Theorem': 'Theorem', 'Theorems': 'Theorem', 'Lemma': 'Lemma',
        'Lemmas': 'Lemma', 'Prop': 'Proposition', 'Props': 'Proposition', 'Proposition': 'Proposition',
        'Cor': 'Corollary', 'Cors': 'Corollary', 'Corollary': 'Corollary'}


def cited(results):
    """the numbered results named in a results field of checks.tsv ("Props S122-S124", "Lemmas 8 and 9", ...)"""
    out = []
    for m in re.finditer(r'\b(Thms?|Theorems?|Lemmas?|Props?|Proposition|Cors?|Corollary)\s+((?:S?\d+(?:\([a-z]\))?(?:\s*(?:,|and|-|–)\s*)?)+)', results):
        typ = ABBR[m.group(1)]
        toks = re.findall(r'S?\d+|-|–', m.group(2))
        i = 0
        while i < len(toks):
            if i + 2 < len(toks) and toks[i + 1] in '-–':
                a, b = toks[i], toks[i + 2]
                pre = 'S' if a.startswith('S') else ''
                out += [f'{typ} {pre}{n}' for n in range(int(a.lstrip('S')), int(b.lstrip('S')) + 1)]
                i += 3
            else:
                if toks[i] not in '-–':
                    out.append(f'{typ} {toks[i]}')
                i += 1
    if re.search(r'\bSection 7\b', results):
        out.append('Section 7')
    return out


def statements(obl):
    """layer 1: the numbered results, with the computational obligations (layer 2) that support each"""
    res = [r for r in csv.DictReader((l for l in open(os.path.join(R_, 'RESULTS.tsv')) if not l.startswith('#')), delimiter='\t')]
    by = {}
    for o in obl:
        if o[1] == 'analytic':
            continue
        for st in cited(o[3]):
            by.setdefault(st, []).append(o)
    out = []
    for r in res:
        os_ = by.get(r['statement'], [])
        proof = [o for o in os_ if o[2] == 'needed']
        if not proof:
            comp = 'no computational obligation (proved by hand)' if not os_ else 'numerical, build or cross-check rows only'
        else:
            worst = min((o[5] for o in proof), key=RANK.index)
            comp = f'{len(proof)} obligations; weakest evidence {worst}'
            if all(o[5] == 'INDEPENDENT_VERIFIED' for o in proof):
                comp += ' (all independently verified)'
        out.append([r['statement'], r['type'], r['part'], r['section'], ','.join(o[0] for o in proof) or '-',
                    ','.join(o[0] for o in os_ if o[2] != 'needed') or '-', 'analytic proof in the paper', comp])
    known = {r['statement'] for r in res}
    unknown = sorted({st for st in by if st not in known and st not in REMOVED_RESULTS})   # v2.31
    return out, unknown


def main():
    obl, ev, note = build()
    st, unknown = statements(obl)
    with open(os.path.join(R_, 'STATEMENTS.tsv'), 'w') as f:
        f.write('statement\ttype\tpart\tsection\tproof_obligations\tother_rows\tproof\tcomputational_support\n')
        for o in st:
            f.write('\t'.join(o) + '\n')
    nst = sum(1 for o in st if o[4] != '-')
    print(f'STATEMENTS.tsv: {len(st)} results; {nst} rest partly on computational obligations, {len(st) - nst} on hand proofs '
          f'(or numerical rows) only' + (f'; rows cite unknown results {unknown}' if unknown else ''))
    with open(os.path.join(R_, 'OBLIGATIONS.tsv'), 'w') as f:
        f.write('obligation\tkind\trole\tstatement\tneeds\tstatus\n')
        for o in obl:
            f.write('\t'.join(x.replace('\t', ' ') for x in o) + '\n')
    with open(os.path.join(R_, 'EVIDENCE.tsv'), 'w') as f:
        f.write('obligation\tmethod\tstatus\tsource\tdetail\n')
        for e in ev:
            f.write('\t'.join(x.replace('\t', ' ') for x in e) + '\n')
    with open(os.path.join(R_, 'PREMISES.tsv'), 'w') as f:
        f.write('obligation\tstatus\tpremise_id\tpremise\tpremise_status\n')
        stat = {o[0]: o[5] for o in obl}
        for k, lst in PREMISES.items():
            for pre, ps in lst:
                pid, ps2 = canon_premise(pre, ps)
                f.write(f'{k}\t{stat.get(k, "-")}\t{pid}\t{pre}\t{ps2}\n')
    with open(os.path.join(R_, 'PREMISE_IDS.tsv'), 'w') as f:       # one line per proof obligation of the premises
        f.write('premise_id\tstatus\tused_by\n')
        use = {}
        for k, lst in PREMISES.items():
            for pre, ps in lst:
                pid, ps2 = canon_premise(pre, ps)
                use.setdefault((pid, ps2), set()).add(k)
        for (pid, ps2), ks in sorted(use.items()):
            f.write(f'{pid}\t{ps2}\t{",".join(sorted(ks))}\n')
    needed = [o for o in obl if o[2] == 'needed']
    cnt = {}
    for o in needed:
        cnt[o[5]] = cnt.get(o[5], 0) + 1
    print(f'OBLIGATIONS.tsv: {len(obl)} rows, {len(needed)} needed proof obligations '
          f'({sum(o[2].startswith("cross") for o in obl)} cross-checks and {sum(o[2].startswith("diagnostic") for o in obl)} diagnostic row not counted); independent evidence: {note}')
    for k in reversed(RANK):
        print(f'  {k:22s} {cnt.get(k, 0)}')
    print(f'EVIDENCE.tsv: {len(ev)} lines, {sum(e[2] == "REJECTED" for e in ev)} rejected logs. '
          'Overall: NOT ALL INDEPENDENTLY VERIFIED')
    return obl, ev


if __name__ == '__main__':
    main()
