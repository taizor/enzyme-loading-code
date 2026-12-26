# enzyme-loading-code — Lean formalization of Theorem 25

**Status (Phase 45).**  Theorem 25 (lambda* = 1/W* when K and P act on every tier, T >= 3) is proved in Lean at the level of the
reaction network:

    theorem EL.Cascade.Theorem25 : Theorem25Statement cascade

Safe side: `EL.Cascade.S151`.  Unsafe side: `EL.Cascade.S54`.  Axioms: propext, Classical.choice, Quot.sound.
Not proved in Lean: the other theorems of the main text.

**To read or to rebuild the proof use the branch `lean-theorem25`**: it contains only what Theorem 25 needs, with a guide to the
proof.  This branch keeps the record of all phases.

To check it:

    lake exe cache get
    lake build EnzymeLoadingLean.Core          # Theorem 25 and exactly what it needs
    echo 'import EnzymeLoadingLean.Core
    #print axioms EL.Cascade.Theorem25' > /tmp/ax.lean && lake env lean /tmp/ax.lean

To know what the theorem says, read only the definitions in Network.lean (Jacobian, e_r, loading, `S151Statement`), the first
half of CascadeNet.lean (species, reactions, enzymes) and Path.lean, Theorem25Forms.lean, EvenForms.lean (W*).

The rest of this file is the log of the phases; statements such as "not proved" below refer to the state at that phase.

## Phases 01-07 (limited trials)

Research branch, separate from the published v2.31 (Zenodo 10.5281/zenodo.24453096; tag v2.31 = 3e68c6e), which is not changed.
Lean 4.36.0, Mathlib v4.36.0 (pinned in `lean-toolchain`, `lake-manifest.json`).

What is proved in Lean (kernel-checked, no `sorry`, no `native_decide`; axioms: propext, Classical.choice, Quot.sound):
- `EL.Cert.sound`: soundness of a checker for nonnegative-coefficient certificates with nonnegative rational multipliers;
- `EL.S88.upart_C1`: condition (C1) of Theorem S88 / Proposition S82 for ONE U part (16 pieces), with the analytic
  facts it relies on (G >= 0 for W >= W*, piece bounds, coverage) stated as hypotheses;
- `EL.S88.align*`: the hand-written statement equals the polynomials of the v2.31 verifier library.

Phase 02 (branch lean-phase02): shared expansions with kernel-proved caches (`EL.S88.stmt_fast`, `EL.S88.fast_C1S`),
a strict certificate check (`EL.Cert.sound_strict`), (C1) for 44 of 50 selected U parts = 704 pieces (`EL.S88.Batch.batch_C1`;
6 very large U parts exceed 8 GB), the crude family lemma for any U part (`EL.S88.crude_family`) and the piece cover
(`EL.S88.piece_cover`).  Report: FEASIBILITY_REPORT_PHASE02_JA.md; design of the final theorem: DESIGN_S151_JA.md.

Phase 03 (branch lean-phase03): path products and sums, the threshold forms of Theorem 25 and W*, delta_i <= beta_i
for every tier, and, for odd T and paths of any length, the region point and the 11 constraints G >= 0 from W >= W*
(`EL.Path.region_and_G`), connected to the certificates (`EL.Path.U001_odd_path`, `EL.Path.batch_odd_path`); support
function basics (`EL.Support`); network definitions and the statements of S151 / S54 / Theorem 25 as Prop definitions
(`EL.Network`, not proved).  Report: FEASIBILITY_REPORT_PHASE03_JA.md; premises: ANALYTIC_PREMISES.tsv.

Phase 04 (branch lean-phase04): the even-T main and additional last forms, delta <= beta for both, the unified
threshold `EL.Path.WstarT`, the region point and G >= 0 for both parities (`EL.Path.region_and_G_all`), connected to
U001 and the 44 certified U parts (`EL.Path.batch_all_parities_path`; this is s_f - bnd >= 0, not the actual (C1)),
Lemma S89 with the even-T identity (`EL.Path.S89_all`, `EL.Path.S89_even_identity`), X_t, Z_t, Pi_t; the abstract
affine Bellman lemma, the base set H0 and DIAG at tier 0 (`EL.Support`); the loading condition now covers every
catalytic enzyme (`EL.Network.LoadingLE`).  Lemma S64 (concrete), S68 and the actual (C1) are NOT formalized.
Report: FEASIBILITY_REPORT_PHASE04_JA.md; audit: SUPPORT_FUNCTION_AUDIT.md.

Phase 05 (branch lean-phase05): the 37 letter maps of Lemma S64 transcribed from the frozen database
(`EL.Letters.letterData`, `converter/letters_to_lean.py`), the tier-dependent reachable sets (`EL.S64.Ht`), the reduction
to 8 rays (`EL.Cones.ray_reduce`) with the 296 letter-ray inequalities checked by the kernel (`EL.Letters.letters_ok`),
the concrete Lemma S64 for every t (`EL.S64.S64_eq`, base step separate), the sided bounds (`EL.S64.prem_sided`), DIAG
(`EL.S64.diag`), the 8-piece bound (`EL.S64.piece_bound`) and the actual condition (C1), s_f - h_{L-2}(-s_U) >= 0, for U001
and the 44 certified U parts on every actual path, both parities (`EL.S64.U001_actual_C1`, `EL.S64.batch44_actual_C1`).
Not proved: that the 37 letters and H0 are complete for the original determinant transfer (Lemma S55), Theorem S88,
Theorem S151, Theorem 25.  Report: FEASIBILITY_REPORT_PHASE05_JA.md; audits: S64_PROOF_AUDIT.md, SUPPORT_FUNCTION_AUDIT.md.

Phase 06 (branch lean-phase06): the 20-state space of the exterior transfer, the local wedge signs and the sign gauge
(`EL.Transfer`); all 1,078 stored vertex letters of the frozen database in Lean (`EL.TierDB`,
`converter/tierdb_to_lean.py`); H0 and the 37 letter maps derived from them as polynomial identities, and the U-ratio
sets of the 20-state products equal to the Phase 05 sets (`EL.Deriv.Horig_eq`), so the actual (C1) of U001 and the 44
certified U parts holds for the original local transfer (level 3a: `EL.S64.U001_level3a`, `EL.S64.batch44_level3a`);
the cone part of Lemma S55: soundness of the cone certificates, all 686 certificates checked by the kernel
(`EL.Cones686`), every letter in the cone of the 392 generators, transfer to words, the U-cone lemma and the domain
W >= 2 n_t - 1 from W >= W* (`EL.Cone`); a sided family lemma and WBOUND for t <= L - 2.  Not proved: the position hull
lemma, the derivation of the stored letters from the network, the class decomposition of words, Lemma S55 as a whole,
Theorem S88, Theorem S151, Theorem 25.  Report: FEASIBILITY_REPORT_PHASE06_JA.md; audits: TRANSFER_COMPLETENESS_AUDIT.md,
GENERATOR_CONE_AUDIT.md.

Phase 07 (branch lean-phase07): the general position hull (`EL.Hull`: H = Δ₁ - Δ₁ and [-1, 1] = [0, 1] - [0, 1]
constructively, the translation by Σ q_i for any length, realizable -> correlated ⊆ independent hull, multi-affine vertex
reduction for any finite number of blocks); an independent generator of the local tier letters from the column templates
(`EL.LGen`), whose vertex letters agree with all 1,078 stored letters in both directions for all 398 local monomials (one
kernel theorem per monomial, `EL.LGen.forward_coverage`, `reverse_coverage`, `letEq_sound`), with block affinity (κ
included) and last-tier translation invariance checked on all monomials, and the generated letters in the generator cones
(`gen_inCone`); Lemma S56 and the classification of closed and open-start words of every length (`EL.Words`); U001 and the
44 certified U parts as U parts of explicit generator tails (`EL.Tails`).  Not proved: the glue lemma of Lemma S55 (the
evaluation of the symbolic letters), the identification with the exterior algebra, the determinant link (level 3c),
Theorem S88, Theorem S151, Theorem 25.  Report: FEASIBILITY_REPORT_PHASE07_JA.md; audits: POSITION_HULL_AUDIT.md,
LOCAL_LETTER_DERIVATION_AUDIT.md, WORD_CLASSIFICATION_AUDIT.md.

Phase 08 (branch lean-phase08): the glue of Lemma S55 for the local letters: evaluation of the packed exponent
polynomials preserved by every operation, with no carry by a structural invariant (`EL.LGen.KPolySem`); symbolic letter =
real template computation (`symLetter_sem`); block affinity of the real letter (κ included), vertex substitution and
used-group coverage, translation on all tiers; composed into `S55_local`, `S55_translate`, `S55_translate_last` and
`S55_word`; completeness of the local monomial rule (`monomials_complete`, zero wedges for repeated laws and five columns).
S88 tail coverage in the kernel: all 4,752 rise x last products recomputed and mapped, 3,792 nonzero, 2,907 distinct tails,
1,716 nonzero U parts, 1,178 K rows (= P rows mirrored), with semantic iff theorems for tails and U parts (`EL.TailCov`,
`EL.TailSem`); the partition 1,650 / 8 / 2 / 32 / 24 of the U parts by untrusted family labels (`EL.TailPart`).  Not proved:
the link to the network matrix (level 3c), the identification with minors, the nonnegativity of the remaining U parts and
K/P rows, Theorem S88, Theorem S151, Theorem 25.  Report: FEASIBILITY_REPORT_PHASE08_JA.md; audits: S55_GLUE_AUDIT.md,
PACKED_POLYNOMIAL_SOUNDNESS.md, LOCAL_MONOMIAL_COMPLETENESS.md, LOCAL_EXTERIOR_SEMANTICS.md, TAIL_COVERAGE_AUDIT.md,
S82_DECOMPOSITION_AUDIT.md, S88_REMAINING_OBLIGATIONS.tsv.

Phase 09 (branch lean-phase09): Lemma S55 at the actual positions of a tier and for words (`EL.TierLink`); the K rows
and mirrored P rows of the tail classes semantically (`K_eq_iff`, `P_mirror`); every stored letter classified on level 1
and the single-variable prefix invariant (`EL.PrefixKP.prefix_inv`: f in {0, 1}, box and Horig for the U ratio, K/P
carrier recurrence with alive / dormant states); the K/P lower bound (`EL.KPStep.kp_value`, `prefix_K`, `prefix_P`);
the coefficient test of all 1,178 K rows on a relaxed region implied by Lemma S89 (`EL.KPCov.kcls_0..58`); Proposition
S82 for the class rising at L - 1 (`EL.S82.S82_split`, `S82_U`) and K, P terms >= 0 on every actual path with W >= W*
(`KP_nonneg_wstar`); the 44 certified U parts as U classes with (C1) on actual paths (`EL.U44.C1U_44`); Theorem S88 on
the 20-state transfer for words of stored letters, conditional on (C1) for 1,648 U classes and on the first family
(`EL.S88Asm.S88_assembly`).  Report: FEASIBILITY_REPORT_PHASE09_JA.md.

Phase 10 (branch lean-phase10): a 5-variable relaxation of the U obligation at the cut (`EL.ULow.W_link`,
`h_sided`, `uLow_sound`, `C1U_of_uLow`), checked by the kernel for 1,302 base U classes (`ucls_0..65`,
`C1U_passList`), reducing (hU) to 359 classes (`remaining_hU10`); the class value on arbitrary 20 x 20 letters, its
multilinearity, the reduction to generator words and the transfer of S88 to letters in the generator cones and at
actual positions (`EL.GenRed.classValM_reduce`, `classValM_eq`, `S88_general`, `S88_letterAt`), conditional on the same
(hU), (hFF).  Report: FEASIBILITY_REPORT_PHASE10_JA.md.

Phase 11 (branch lean-phase11): exactness of the remaining U set by linear label checks (`EL.RemSet.rem_iff`,
`cover`); domain constraints at the cut (`EL.ULowDom`); a multiplier low-dimensional certifier with the sign convention
D p = r + sum lambda prod g over the 8 pieces of the support function (`EL.ULowM.certOK_sound`, `C1U_of_uM`); C1U for
309 further base U classes (`C1U_idsM`) and the reduction of (hU) to 50 classes (`remaining_hU11`).  Report:
FEASIBILITY_REPORT_PHASE11_JA.md.

Phase 11 continued: linear forms of the threshold forms z >= b0, z >= bL2 in cut quantities (`EL.ULowDom.b0_even`,
`b0_odd`, `bL2_cut`) close the last 8 base classes (`EL.ULowM.C1U_of_uM2`; all 1,650 base classes); a certifier on
parameterized regions (`EL.ULowG.C1U_of_uG`) gives C1U for the 8 split classes on integer paths (`C1U_split`) and for the
2 base4 classes for m >= 4 (`C1U_base4`); `remaining_hU13` leaves the 32 vertex classes and base4 at m <= 3.

NOT proved: Theorem S88, Theorem S151, Theorem 25 (main text). See FORMALIZATION_MAP.tsv and FEASIBILITY_REPORT_JA.md.

Phase 12 (branch lean-phase12): the exact chain decomposition of the support function by the top non-carrier letter
(`EL.Chain.chain_le`, `chain_stop`, `Cst_closed`, `concat`), the stop-tier variables and the forms of Theorem 25 in them
(`EL.Vx.beta_tau`, `delta_tau`, `betaExtra_tau1`), the constraints of the regions U, D, U0 on the actual path
(`EL.Vx.cutG_nonneg`, `gD_nonneg`, `gU0_nonneg`), the stop bounds with letter and point domination
(`EL.Vx.K_le_letB`, `K_le_letH0`, `K_dom`, `ip_pt_dom`), and (C1) for the 32 vertex classes and the 2 base4 classes on
every actual path, every m (`EL.Vx.C1U_vx34`; 1,336 + 336 chain inequalities, z = W + 1 kept as a variable).  The
obligation (hU) of the S88 assembly now holds for every U class outside the first family (`EL.Vx.remaining_hU14`,
integer paths); (hFF) remains.  Report: FEASIBILITY_REPORT_PHASE12_JA.md.

Phase 13 (branch lean-phase13): the first family.  The prefixes are classified by their top non-carrier letter
(`EL.FF.pre_class`: with f = 1 the ratio lies in H_t, and in the dead hull H_d,t when neither K nor P is entered); the
dead hull has the chain bound with the X / uT letters as stops and the three dead first points at τ = 0, the C0 letters
of ratio −1 and n − 1 being dominated (`EL.FF.dead_le`); the dead certificates add the forms Q₀ and Q_{L−2} of
Theorem 25 (`EL.FF.qxF_nonneg`); entered K / P triples are compensated by E = k₁ (W − M − 1) − |k₂| (M + 1)
(`EL.FF.kp_alive`, `alive_le`).  The 24 compensated first-family tails are nonnegative against every single-variable
prefix (`EL.FF.hFF_proved`), so the S88 assembly holds without hypotheses on integer paths (`EL.FF.S88_full`).
Report: FEASIBILITY_REPORT_PHASE13_JA.md.

Phase 14 (branch lean-phase14): Theorem S88 of the supplement as stated there, without hypotheses: for T ≥ 4 tiers,
integer sizes ≥ 1 and W ≥ W*, each of the 4,752 tails has a nonnegative value against every word of single-variable
letters (`EL.S88Paper.S88`), and every connected word rising once at L − 1, with letters at actual positions, has a
nonnegative value (`EL.S88Paper.S88_class`); the single-variable letters keep level 1 (`single_var_level`).  The link
from transfer words to the network determinant (Lemma S52, level 3c) is needed for Theorem S151, not for S88.
Correspondence: S88_STATEMENT_AUDIT_JA.md; report: FEASIBILITY_REPORT_PHASE14_JA.md.

Phase 15 (branch lean-phase15): Proposition S59 of the supplement (sub-path monotonicity, hypothesis (H1) of
Proposition S58) for every T ≥ 4 and real sizes ≥ 1: W* of the path without its last tier, or without its first tier,
is at most W* of the path (`EL.H1.S59_last`, `EL.H1.S59_first`), and so is W* of every contiguous sub-path with at
least three tiers (`EL.H1.S59_sub`).  Correspondence: H1_S59_AUDIT_JA.md; report: FEASIBILITY_REPORT_PHASE15_JA.md.

Phase 16 (branch lean-phase16): Lemma S57 (every middle letter's column into the final state is a nonnegative
combination of last letters' columns; 727 certificates checked in the kernel, `EL.S57.S57_col`), Lemma S56 on products
of stored letters (levels, positivity into Lo and out of Up, factorization at cuts of level 0 and 3), and Proposition
S58 with the threshold as a parameter (`EL.S58.reduction`: (H0), (H1), (H2) on connected words imply that every word of
every closed or open-start path is nonnegative).  (H0) and (H1) hold for W* on paths of >= 4 tiers and sub-paths of
>= 3 tiers (`EL.S58.H0_WstarT`, `H1_WstarT`).  Correspondence: S58_AUDIT_JA.md; report: FEASIBILITY_REPORT_PHASE16_JA.md.

Phase 17 (branch lean-phase17): simplification.  Lemma S57 is now a single check: the entries of every middle letter
into the final state are, literally, those of some last letter (or there are none), so its final column equals a last
letter's column for all n and W (`EL.S57.coinc_ok`, `S57_col`); the 727 combination certificates were removed.
Proposition S58 is now stated for a fixed ambient path and W (`EL.S58.reduction`, the form of S60): only W >= 2 N_u - 1
and the nonnegativity of connected words of its pieces are assumed, no threshold and no (H1); the threshold form is the
corollary `reduction_threshold`.  Report: FEASIBILITY_REPORT_PHASE17_JA.md.

Phase 18 (branch lean-phase18): simplification of the U obligation (hU) of S88.  Condition (C1) is linear in the U part,
and the U parts of the 1,692 classes outside the first family lie in a cone spanned by 24 extreme directions: 1,664
classes are nonnegative combinations of 30 triangles of base classes (Cramer signs checked on the domain
W >= 8b + 5bc - 1, which holds on every actual path, `EL.UCone.dom_A`), and 4 more classes join the base.  (C1) for the
28 base classes (from existing certificates) gives (hU) (`EL.UConeBase.hU_cone`); S88Paper no longer depends on the
Phase 10-14 chain (189 -> 146 files).  Report: FEASIBILITY_REPORT_PHASE18_JA.md.

Phase 19 (branch lean-phase19): the proof of S88 no longer depends on the Phase 02 batch of 44 certified U parts.  Of
the 9 base classes that used it, 5 get new exact multiplier certificates (`uclsM`, `uclsM2`) and 4 keep the batch
certificates of their own entries only (UBase4Data, UBase4), via the generic connection `EL.U44.C1U_of_aligned`
(UAlign).  The batch statements moved from GLink, BothG, ActualC1, Tails and S88Asm to Level3a, TailsBatch and
S88Asm44 (same names).  S88Paper: 146 -> 128 files, 5.08 -> 3.22 MB.  Report: FEASIBILITY_REPORT_PHASE19_JA.md.

Phase 20 (branch lean-phase20): mirror symmetry of the U obligation.  The reachable U ratios are symmetric under
(y1, y2) -> (y2, y1) (`EL.S64.Ht_mirror`), so (C1) of a class gives (C1) of the class with s1 and s2 exchanged
(`EL.UMirror.C1U_mirror`); the 1,716 U parts are closed under this exchange (779 pairs, 158 fixed classes).  The cone
check covers one class of each pair (911 entries, 18 triangles; before 1,664 and 30) and 14 of the 28 base classes are
proved directly (UBase: 2 batch entries).  UConeChecks 3,888 -> 2,027 s; S88Paper 128 -> 123 files, 3.00 MB.
Report: FEASIBILITY_REPORT_PHASE20_JA.md.

Phase 21 (branch lean-phase21): mirror symmetry of the class value.  The mirror σ of the level-1 states (e1 <-> e2,
K <-> P) maps every stored middle letter and every first letter to a stored letter on its level-1 block (kernel
checks), so the prefix rows are closed under σ (`EL.FF.pre_mirror`); the 24 first-family tails form 12 mirror pairs,
and U + K + P is invariant, so (hFF) for 12 certified tails gives (hFF) for their mirrors (`EL.FF.ff_value_mirror`).
FFData2, 3, 5 and FFCheck2, 3, 5 are removed.  S88Paper: 118 files, 2.83 MB.  Report: FEASIBILITY_REPORT_PHASE21_JA.md.

Phase 22 (branch lean-phase22): plan to Theorem S151 (ROADMAP_S151_JA.md).

Phase 23 (branch lean-phase23): short paths of the induction of Proposition S58.  Proposition S60 (`EL.S58.S60_thr`),
(H0) for three tiers (`H0_T3`), the one-tier open problems (`open_len1`), and Proposition S150 for two tiers: a
connected two-tier word is a projection on its cut level of a product of generator cones (`EL.Short.piece2`); closed
pieces (778 values) pass one coefficient test with the bound of the ambient three-tier path (`closed2`, `B2C_le`),
open pieces (5,470 values) with the S60 bound (`open2`, `B2O_le`).
Report: FEASIBILITY_REPORT_PHASE23_JA.md.

Phase 24 (branch lean-phase24): Proposition S150 for three tiers, completing the short paths.  Coefficient signs of
a polynomial are decided by one evaluation at the Kronecker point X_v = 2^(64·10^v) and one `land`
(`EL.Kron.kron_cn`); word values are kept as expressions of letter entries (`EL.Kron.KE`) and never expanded, with
exponent and coefficient bounds read from the expression (`tree_cn`).  Closed paths (`EL.Short.closed3`) use the
three forms of the path and value − Q_i for 10 triples; open-start paths (`open3`) reduce their start rows to 18 + 42
extreme rows by 196 cone certificates (`row_comb_nonneg`).  Report: FEASIBILITY_REPORT_PHASE24_JA.md.

Phase 25 (branch lean-phase25): the two-tier tests use the Kronecker test as well (`EL.Short.pair_nonneg`, Short2K;
about 5 min -> 46 s of kernel time); the polynomial expansion (ShortPoly) is removed and `piece2` takes the generator
pair statement as a hypothesis.  Report: FEASIBILITY_REPORT_PHASE25_JA.md.

Phase 26 (branch lean-phase26): the cone reduction of the S88 U parts by the Kronecker test (`EL.UCone.entK_all`,
`triK_all`, `C1U_of_entryK`; positivity `EL.Kron.kron_pos`; exponent bounds per variable `tree_cnV`).  The 162 stored
cross products are removed and the check takes about 1 min instead of 34.  `EnzymeLoadingLean.Core` builds only the
results on the route to Theorem S151 (143 files).  Report: FEASIBILITY_REPORT_PHASE26_JA.md.

Build: `lake exe cache get && lake build` (about 12 min on 2 CPUs, peak about 5.1 GB). Tests: `bash tests/run_tests.sh` (Phase 07: `bash tests/run_phase07.sh`, 81 tests; Phase 08: `bash tests/run_phase08.sh`, 93 tests; Phase 09: `bash tests/run_phase09.sh`, 106 tests; Phase 10: `bash tests/run_phase10.sh`, 115 tests; Phase 11: `bash tests/run_phase11.sh`, 134 tests and the test-ID check; Phase 12: `bash tests/run_phase12.sh`, 145 tests including the test-ID check; Phase 13: `bash tests/run_phase13.sh`, 155 tests including the test-ID check; Phase 14: `bash tests/run_phase14.sh`, 160 tests including the test-ID check; Phase 15: `bash tests/run_phase15.sh`, 167 tests including the test-ID check; Phase 16: `bash tests/run_phase16.sh`, 174 tests; Phase 17: `bash tests/run_phase17.sh`, 177 tests; Phase 18: `bash tests/run_phase18.sh`, 181 tests; Phase 19: `bash tests/run_phase19.sh`, 186 tests; Phase 20: `bash tests/run_phase20.sh`, 191 tests; Phase 21: `bash tests/run_phase21.sh`, 196 tests; Phase 23: `bash tests/run_phase23.sh`, 201 tests; Phase 24: `bash tests/run_phase24.sh`, 207 tests; Phase 25: `bash tests/run_phase25.sh`, 208 tests; Phase 26: `bash tests/run_phase26.sh`, 211 tests).
Code: MIT. Documents: CC BY 4.0.

## Phase 27 (Proposition S91, (C2) and (C3))

`EL.S91.S91_KP` (EnzymeLoadingLean/S91KP.lean): for the class that rises at L − 2, the K and P terms of every word are
≥ 0 for T ≥ 4 and W ≥ W*.  The K row of a tail (rise r, single letter s, last generator e) is Σ_p B_p u_p over the three
level-2 parts; the test is linear in u_p, and every part is a Cramer combination with nonnegative coefficients of 14, 14
or 12 generator parts.  The kernel checks 9,888 generator tests, 2,772 memberships and 119 triangles
(S91KPCheck, about 5 minutes) in place of the 46,420 rows of v2.31.  Data: converter/s91_kp/gen_s91kp.py →
EnzymeLoadingLean/S91KPData.lean (untrusted hints).  Tests R20, R21, P25; audit/AxiomAudit27.lean.

## Phase 28 (Proposition S91, (C1))

`EL.S91.S91_class_all` (EnzymeLoadingLean/S91UExc.lean): for T ≥ 4 and W ≥ W*, the value of every word of the class
that rises at L − 2 is ≥ 0 unless its tail is one of the 48 coupled tails.  (C1) at the cut L − 3 (`S91C1`,
`actual_C1_3`) is proved for 21 certified base U parts (certificates of v2.31, S91UCert); the non-coupled U parts are
nonnegative combinations of the 42 base vectors, through the pieces B_p(r) g (S91UPieces) or, for 12,838 tails that
use a bad piece, directly.  Data: converter/s91_u/gen_base.py, gen_s91u.py,
gen_zero.py.  Tests R22, R23, P26; audit/AxiomAudit28.lean.


## Phase 29 (Proposition S91, (C1), simplified)

The U route now uses its own triangulation of the level-2 parts (151 part triangles, `ptris`, `pmemH`), chosen to avoid
the generator parts that give bad pieces.  Only 104 of the 934 parts need a bad vertex, so the exceptional tails drop
from 12,838 to 1,512 (plus the 48 coupled tails), checked in S91UExc0 and S91UExc1 (about 6 minutes instead of about
68).  The main theorem `EL.S91.S91_class_all` is unchanged.  Data: converter/s91_u/gen_base.py, gen_s91u.py.
Tests R24, R25, P27; audit/AxiomAudit29.lean; tests/run_phase29.sh.

## Phase 30 (Proposition S92, alive words of the coupled tails)

`EL.S91.S92_alive` (EnzymeLoadingLean/S91Alive.lean): for a coupled tail, the value is ≥ 0 when the prefix has f = 0
or a live K or P part.  An alive K part gives K term ≥ E − |s_c| (`kp_alive`, `prefix_K_alive`); with
Ka Π′ + b c ≤ W + 1, Ka (E − |s_c|) ≥ k₁ Dz − s₁ s_c Ka − s₂ k₂ Q (`alive_weak`), and the alive vector
(Ka t₁ + k₁ Dz − s₁ s_c Ka − s₂ k₂ Q, Ka t₂, Ka t₃) lies in a U triangle of the 42 base vectors (14 triangles,
S91AliveCheck, about 42 seconds), so no certificate beyond the 21 base certificates is needed.
`EL.S91.S91_class_alive`: the class value is ≥ 0 except for the dead words of the coupled tails (Proposition S92
proper, next phase).  Data: converter/s91_u/gen_alive.py.  Tests R26, R27, P28; audit/AxiomAudit30.lean.

## Phase 31 (Proposition S92, dead words; the class rising at L − 2 in full)

`EL.S92.S92_dead`, `EL.S92.S91_class_complete` (EnzymeLoadingLean/S92.lean): every word of the class that rises at
L − 2 has value ≥ 0 for T ≥ 4, W ≥ W*.  Route of the paper (Proposition 109): the dead prefixes satisfy the chain bound
−u·y ≤ Am τ m · max(u₁, u₂) for a stop tier τ (`dead_inv`, S92Dead, by induction on the prefix with the letter maps
of the database); the stop tier enters only through A = Am τ m and B = Bp τ m ≥ 0, which are tied to the rule forms of
Theorem 25 (`beta_link`, `delta_link`, `Q_link`, S92Chain); the identity
s_f − A M = Q + A((a+1)(b+1)x − M) + (s_f − z² + bx + (b+1)az) + (a+1)(b+1)Bz (`ext_alg`) closes the 32 extreme coupled
U parts, the other 16 lie in U triangles of {base vectors, extremes, e_f} (S92Check, about 45 seconds).  No stop-tier
region and no DEAD certificate of v2.31.  Data: converter/s91_u/gen_dead.py.  Tests R28, R29, P29;
audit/AxiomAudit31.lean.

## Phase 32 (Lemma S136 (c); Proposition S137, K and P terms)

EnzymeLoadingLean/S136.lean: the rule bounds of Theorem 25 (`beta_ge3`, `W_ge_3n`, `W_ge_entry`), U-DIAG (`diag_l1`)
and Lemma S136 (c) (`boxe_inv`: every K triple and mirrored P triple of a prefix is dormant or alive with |c| = 1 and
d₁ − |d₂| ≥ 1; letter data checked by `hint2_ok`), with the K-term bound `kterm_boxe`.  EnzymeLoadingLean/S137.lean:
the value `classVal1` of a closed level-1 word and its split; S137-KP for the 42 level-1 last generators (`kp1_all`,
Kronecker checks) and `S137_KP`.  The U term of S137 ((C1) at the cut L − 1) and the coupled generators come next.
Tests R30, R31, P30; audit/AxiomAudit32.lean.

## Phase 33 (Proposition S137 in full)

`EL.S92.S137_class` (EnzymeLoadingLean/S137Class.lean): every closed level-1 word (prefix of length m + 2, one of the
42 level-1 last generators) has value ≥ 0 for T = m + 4 ≥ 4, W ≥ W*.  (C1) at the cut L − 1 (EnzymeLoadingLean/S137C1.lean:
`lvl2` applied twice, `stmt1`, `actual_C1_1`, `certsOK1`) is needed for 54 vectors (22 U parts and the 32 alive vectors
u + (t_K1 ∓ t_c, 0, 0) of the 8 coupled generators); all lie in the cone of 9 of them, so only 9 vectors carry
certificates (copied from certificates/s137_cert.json.gz of v2.31, checked in S137C1CertA/B/C, about 100 s each; the
alive certificates of v2.31 use absp(t_c), and the same multipliers certify both signs ∓ t_c since absp(t_c) ∓ t_c has
nonnegative coefficients), the others lie in 14 triangles (Kronecker checks of the Cramer numerators on Dom).  Dead words:
`dead_inv` at length m + 2 and `A2_bound` (A₂ x ≤ z², S137Dead) remove the stop tier; per coupled U part three Kronecker
checks (u_big ≥ u_small ≥ 0, s_f x ≥ u_big z²).  Data: converter/s91_u/gen_s137c1.py.  Tests R32, R33, R34, P31;
audit/AxiomAudit33.lean.

## Phase 34 (level-2 prefixes; Proposition S139, Step 1)

EnzymeLoadingLean/S139Lev2.lean: Lemma S93 from the database (`mid2_all`: every middle letter has no level-2 block or
the block `spec2` of its map and shape) and the level-2 prefix `pre2`; `lev2_inv`: the prefix row is zero or keeps the
KU and PU leads with both kp of the form G kp(0) + κ⊥·w for one affine map y ↦ G y + w (the U maps of level 1), with the
sided invariant |G| F₀(±u) + u·w ≤ F_t(u) (Lemma S138 (b); one letter-ray inequality per map from the S64 bounds,
`letter_sided`).  No ratio of the start or of the cut is formed.  EnzymeLoadingLean/S139U.lean: the sided body `InF`,
`ratio_body`, `kp_ratio`, (C1) on the body `C1F` (linear, mirror-symmetric) and Step 1 at the cut L − 1 without U-DIAG
(`pieceNd`, `stmtN`, `C1F_of_certsN`).  EnzymeLoadingLean/S139Step1.lean: `S139_step1`: for the 23 starts, every prefix
of length m + 2 and the 29 last generators of Step 1, the non-KP terms of the value are ≥ 0.  Start ratios in the body
of tier 0 (`start_ratio`), split starts as the sum of their KU and PU parts, and the 120 Step 1 vectors in the cone of 12
vectors (6 certified, S139Step1CertA/B, and their mirrors; 20 triangles, Kronecker checks on Dom(n₀, 1, c, W) with
`dom_S139`).  Data: converter/s139/gen_s139c1.py.  Tests R35, R36, R37, P32; audit/AxiomAudit34.lean.

## Phase 35 (Lemma S138 (d); Proposition S139 for the last generators of Step 1)

EnzymeLoadingLean/S139KP.lean: `kp_inv` (Lemma S138 (d)): the KP row of every level-2 prefix satisfies |kt| ≤ kp and
|pt| ≤ kp (a zero row included, so no alive / dead distinction).  Carriers keep it (`carOK`, W ≥ 3n); an entry FC
(C1) builds it from KU (PU) with the start lead conditions kt ≥ |pt| (pt ≥ |kt|), |Y|₁ ≤ 2Π − 1 on the sided body
(`InF_l1`), the data checks `fcOK` (`c1OK`) of Phase 32 and W ≥ n_s (2Π_s + 1).  `kp_term`: with KPPART
(q_k ≥ ‖q_l‖₁, all 33 last generators) the KP terms are ≥ 0.  EnzymeLoadingLean/S139Class.lean: `S139_value`: the value
of every closed word that rises at tier 0 is ≥ 0 for the 23 starts and the 29 last generators of Step 1 (the special
generators 175, 181, 247, 255 remain).  Tests R38, R39, P33; audit/AxiomAudit35.lean.

## Phase 36 (Proposition S139, special last generators: dead words, elimination of the stop tier)

EnzymeLoadingLean/S139DeadAlg.lean, S139DeadChain.lean.  For the special last generators 175, 181, 247, 255 and a
word whose KP row is zero at the cut, the chain bound S of the measured U row (lead L, second component ±k) satisfies
(c + 1) S ≤ V = (W + 1) L − c σ k (≤ the value) for every stop tier τ ≤ m + 2 (`dead_17`, `dead_19`, `dead_13`,
`dead_21`, `dead_23`, `dead_27`, the six start families).  The chains split by coordinate (the U maps act by one scalar
g on both coordinates and the stop tier depends on the letters only), so S ≤ L Am + k Ap (σ = +1) or (L + k) Am
(σ = −1).  The stop value is eliminated with the Theorem 25 quadratic at τ (`Q_link`; new `Q_link1`, `Q_link2` for
τ = m + 1, m + 2) by one ring identity (`dead_alg_pos`, `dead_alg_neg`), the second chain contributes through
B ≥ n₀ · (product) (`Bp_ge`, `c2_ge`), and the remaining cores are nine polynomials in c − 1, n₀ − 1,
W − (2(c + 2)(n₀ + 1) + c − 1) with nonnegative coefficients (`positivity`).  Tests R40, R41, P34;
audit/AxiomAudit36.lean.

## Phase 37 (Proposition S139, special last generators: chain invariant of the U rows, dead value)

EnzymeLoadingLean/S139DeadInv.lean: `uchain_inv`: for every level-2 prefix (alive or dead), either the KP row is alive
since the start through carriers only, or the ratio y = G Y₀ + w satisfies the chain bounds −y_i ≤ Am τ t + e_i Π,
y_i ≤ Ap τ t + e_i Π at the last stop tier τ.  Every letter except the carriers of ratio −1, −(n + 1) is a stop: X and
uT maps (`xMaps`), carriers of ratio n − 1, and the entries FC, C1 whose U maps are X maps moved by (0, 1), (1, 0)
(`hintSOK`, kernel check); the shift e₁ (e₂) of a C1 (FC) stop leaves the KP lead equal to ± the PU (KU) lead (`KPc`).
The steps are the level-1 steps `x_step`, `c_step` in the directions e₁, e₂ with the sided bounds of `SInv`.
EnzymeLoadingLean/S139DeadVal.lean: `dead_tau_negS` and `dead_val_Ppos`, `dead_val_Pneg`, `dead_val_Kpos`,
`dead_val_Kneg`: for a dead word (KP row zero at the cut) V + (c + 1) kp_PU ≥ 0 (lasts 175, 181) or
V − (c + 1) kp_KU ≥ 0 (lasts 247, 255), given per-pair polynomial checks (converter/s139/check_dead_pairs.py lists
them; all 60 pairs have nonnegative cores).  Tests R42, R43, P35; audit/AxiomAudit37.lean.

## Phase 38 (Proposition S139, special last generators: dead words closed)

EnzymeLoadingLean/S139DeadData.lean, S139Dead.lean.  `S139_dead_ik`: for T = m + 4 ≥ 4, W ≥ W*, every start and
special last generator (175, 181, 247, 255), a closed word whose KP row is zero at the cut has val01 ≥ 0 (its value,
since the KP part is zero).  The per-pair data are a table of 92 records `DPair` (measured row, zero row, sign of the
second component, shift flag, start ratio) checked by one kernel computation `dead_all` (Kronecker positivity of the
cores `coreE`/`brE`, the leads, the column of the last generator and the start ratio).  Starts without a KP row use
explicit ratios (ε₁ n₀, ε₂ n₀) in the hexagon of the body F₀ (`hex_body`).  Tests R44, R45, P36;
audit/AxiomAudit38.lean.

## Phase 39 (Proposition S139 closed)

EnzymeLoadingLean/S139Alive.lean, S139Special.lean.  `S139_class`: for T = m + 4 ≥ 4 and W ≥ W*, every closed word
that rises at tier 0 (23 starts, every prefix of length m + 2, the 33 last generators `lastsAll`) has value ≥ 0.  For
the special last generators alive and dead words are one argument (`S139_special`): the KP part is ≥ W π₁₈
(q₁₈ − |q₁₆| − |q₁₇| ≥ W), the chain invariant gives U ≥ −(c + 1) Π X with X ≤ π₁₈ (a shifted stop leaves the KP lead
≥ the source lead; the KP row alive since the start has π₁₈ ≥ π₀,₁₈ ≥ L + k, `carrier_grow`), and (c + 1) Π ≤ W
(`W_ge_Pi`); dead words are the case X = 0.  The extra per-pair data (`aliveOK`) are one kernel check.  Tests R46, R47,
P37; audit/AxiomAudit39.lean.

## Phase 40 (Theorem S98, the bounce class)

EnzymeLoadingLean/S98Def.lean, S98Cone.lean, S98Check.lean, S98Step.lean, S98.lean.  `S98_bounce`: for T = m + 4 ≥ 4,
integer sizes ≥ 1 and W ≥ W*, every connected word (closed or open start, all stored letters, value `EL.S58.val`) with a
bounce has value ≥ 0.  The induction runs over the cuts instead of the number of bounces: one polyhedral cone per level
for the left rows (`CL1`, `CL2`) and for the right columns (`CR1`, `CR2`), kept by every stored letter (`midOK`, kernel
checks in S98Check, about 280 s and 10 GB).  This replaces Lemma S95 and Propositions S96, S97 and needs neither the cone
generators nor the level-2 projection.  T ≤ 3 is left to S150.  Tests R48, R49, P38; audit/AxiomAudit40.lean.

## Phase 41 (open-start paths, Propositions S140 to S149)

EnzymeLoadingLean/S140Def.lean, S140Check.lean, S140.lean, S149Def.lean, S149Check.lean, S149CheckRise.lean, S149.lean.
`open_all`: for T = m + 4 >= 4 and W >= W*(n', n_0, ..., n_L) (the threshold of Proposition S60), every connected word of
an open-start path has value >= 0.  `S149_raw`: without a bounce this holds for every T >= 2 as soon as
W + 1 >= n_0 M (3 n_L + 4) + M.  One cone per level for the left rows replaces the case analysis of S141 to S149: at level
1 the ratio y lies in the hexagon |y1|, |y2|, |y1 + y2| <= B, |y1 - y2| <= B + Pi with B = (2 n_0 + 1) Pi - 1; at level 2
|kp| <= (B + 4 Pi / (3 n_L + 4)) times the lead.  First letters 0 -> 2 (S140) use the right cone `CR2` of Phase 40.  The
kernel checks need up to 13 GB (S149CheckRise); build the heavy files one at a time.  Tests R50 to R54, P39, P40;
audit/AxiomAudit41.lean.

## Phase 42 (closed words that rise at 1 <= j <= L - 3, Propositions S99 to S135)

EnzymeLoadingLean/S135Sums.lean, S135Ineq.lean, S135Lev2.lean, S135Last.lean, S135Prefix.lean, S135RiseDef.lean,
S135Chain.lean, S135Rise.lean, S135RiseCheckT.lean, S135RiseCheckF.lean, S135RiseInv.lean, S135.lean.  `S135_word`: for
T = m + 4 (L = m + 3), integer sizes >= 1 and W >= W*, every connected word of a closed path (all stored letters, value
`EL.S58.val`) without a bounce that rises from level 1 to level 2 at a tier 1 <= j <= L - 3 has value >= 0.  The 33
computational obligations of the supplement are replaced by one invariant per cut (`Inv2`) with closed-form errors
theta_j = X_j (Z_j + 2) / (W - X_j) (global) and X_j (Z_j + 1) / (W - X_j) (chains), and by finite kernel checks: a rise
letter is checked at the 8 vertices of the sided polygon and the 4 + 4 vertices of the K and P boxes; nine letters per
block are chain steps for a dead prefix (`CL_step`).  The two rise checks need about 5 minutes and 8 GB each.  Not yet
done: one statement for all closed words (the theorems S88, S91, S137, S139 are stated for the cone generators), the
link of the transfer matrices to the vertex values, and Theorem S151.  Tests R55 to R58, P41, P42;
audit/AxiomAudit42.lean.

## Phase 43 (the safe side of the transfer matrices, M1 complete)

EnzymeLoadingLean/ClosedAll.lean, SafeTransfer.lean, SafePositions.lean.  `closed_all`: every connected word of a closed
path with T >= 4 tiers has value >= 0 for W >= W*.  `safe_transfer`: for T >= 3 and W >= W* EVERY word (connected or not)
has value >= 0 (Proposition S58 with the closed prefixes and open-start pieces); `safe_transfer2` is T = 2.
`safe_positions`: the same for the local letters at arbitrary realizable positions of the tiers (Lemma S55); no stored
letter occurs in this statement.  The class theorems S88, S91, S137, S139 are extended from cone generators to all
letters by linearity in one letter at a time (`letter_red`).  These are theorems about products of 20 x 20 matrices.
Not yet done: Lemma S52 (these products are the coefficients of the determinant), the cascade network, Theorem 1 of the
main text and Lemma 3, hence Theorem S151.  Tests R59, R60, P43, P44; audit/AxiomAudit43.lean.

## Phase 44 (Theorem S151)

`EL.Cascade.S151`.  The route from the transfer matrices to the network is much shorter than in the paper:
1. SignReduction.lean, `stable_of_kernel`: at a fixed state shrink the net fluxes to zero; at detailed balance -J X is positive
   semidefinite, so the sign can only change where e_r(J) = 0.  It is enough that the only tangent vector of a steady flux
   that satisfies the conservation laws is 0.  (Replaces Theorem 1, Lemma 2 and Lemma 3.)
2. Minors, TierElim, ChainInj: the 20 states are the minors of a 3 x 3 matrix, the transfer is the elimination of one
   variable (`transfer_schur`, `chain_inj`).  (Replaces Lemma S52.)
3. LetterTensor, TierExpand, TierCone: the transfer of a tier is a nonnegative combination of the local letters (`tier_cone`).
4. ChainPos: `safe_transfer` (Phase 43) gives >= 0, one monomial gives > 0.
5. CascadeKernel, CascadeNet, CascadeMain: `cascade_kernel`, the network, `S151`.  CascadeExists: the hypotheses are
   satisfiable.
`EnzymeLoadingLean.Core` now builds S151 and exactly what it needs.  Tests R61 to R63, P45 to P47; audit/AxiomAudit44.lean.

## Phase 45 (Theorem S54 and Theorem 25)

`EL.Cascade.S54`, `EL.Cascade.Theorem25`.  SignFlip.lean: at fixed fluxes e_r(J) is affine in each 1/x_s, so a zero next to correct signs
forces e_r = 0 identically (`exists_negative`).  CascadeFlip.lean: a list of strict inequalities on a tangent vector gives such
a zero, by separation (`unsafe_of_data`).  SharpChain.lean: the amplification along the tiers (`chain_unsafe`).  Sharp.lean: eliminating
one parameter gives exactly the forms of Theorem 25.  No tables.  (Replaces Theorem S53 and the use of Lemma S22.)
Tests R64, P48, P49; audit/AxiomAudit45.lean.

## Phase 46 (Theorem 5)

`EL.NSite.Theorem5`, `Theorem5_clamped` (n-site cycles, safe loading exactly 1/(n-1)) and `EL.Cascade.S54_unstable` (a positive real
eigenvalue above the threshold of Theorem 25).  Files Eigen, NSite, NSiteNet; no tables.  Tests P50 and P51 are in the branch
`lean-theorem25`.

## Phase 47 (a short proof of the safe side of Theorem 25)

The safe side (Theorem S151) has a proof without certificates: propagation of the conservation laws (Propagate), the envelope of the
tiers (Envelope), the chain and the final cases (ShortCore).  The complete development, 20 modules that build in about 3.5 minutes, is the
branch `lean-theorem25-short`.  This branch contains only the first three files.

## Phase 48 (a general criterion; Theorems 5, 7, 18, 21, 24, 25)

A criterion for every network of chains of reversible enzymatic steps, and six theorems of the paper derived from it with one definition of the
networks, without certificates: branch `lean-general` (21 modules, about 4 minutes).

## Phase 49 (Theorems 19, 20, 22, 23)

The threshold theorems for paths of any length, both sides, without transfer matrices and without certificates: branch `lean-long-paths` (17c97440ba73248d49850533c2930a6c10bf23d7),
28 modules, about 6 minutes.  Together with Phase 48: Theorems 5, 7 and 18 to 25.  Report: `FEASIBILITY_REPORT_PHASE49_JA.md` (Japanese).

## Phase 50 (cheaper verification)

Same theorems; one file with all definitions and statements, only the used part of Mathlib, a second kernel: branch `lean-light` (bbb0fe967141c7338ba64ad9738fc1c302d622ff).
Report: `FEASIBILITY_REPORT_PHASE50_JA.md` (Japanese).

## Phase 51 (all numbered statements)

Branch `lean-all` (19acb9b): Theorems 1, 12 to 14, Corollaries 6, 26, 27, Propositions 4 (exact part), 11 and 15 to 17 in addition to Theorems 5, 7 and 18 to 25.
Composition at one common species, extension of the unsafe side to connected networks, flux directions.  Report (Japanese): `FEASIBILITY_REPORT_PHASE51_JA.md`.

## Phase 52 (before publication)

Branch `lean-final` (09c4c09): Theorem 5 with the kinase clamped, the crossover of Theorem 18, the rank condition of Theorem 1, forests of modules; workflow `check`.  Report (Japanese): `FEASIBILITY_REPORT_PHASE52_JA.md`.
