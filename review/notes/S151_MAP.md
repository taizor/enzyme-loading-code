# Theorem S151: remaining proof map (v2.13, Priority E)

Generated from `S151_MAP.tsv` (`python3 review/s151_map.py`, after `review/ledger.py`). A computational obligation counts as
closed only when INDEPENDENT_VERIFIED; analytic premises are listed by id in `PREMISE_IDS.tsv`.

| component | obligations | independent | open (obligation, current evidence) |
|---|---|---|---|
| H1: sub-path monotonicity | 3 | 3 | - |
| H2: S88 | 2 | 0 | P103_verify (rerun), P105 (rerun) |
| H2: S90-S92 | 8 | 0 | P112_sym (rerun), P113_kp (rerun), P113_vert (rerun), P113_cert (rerun), P113_open (rerun), P113_bad (rerun), P114_cone (rerun), P114_sym (rerun) |
| H2: S135 (words rising once at 1 <= j <= L - 3) | 30 | 13 | L147 (rerun), L149 (rerun), L150 (rerun), C157_charts (rerun), L152 (rerun), C157_b4 (rerun), C157_btop (rerun), C157_cb3 (rerun), C157_cb12 (rerun), C157_cpre (rerun), C157_charts (rerun), C157_e (rerun), C157_d2 (original), C157_d1 (rerun), C157_d1bnb (rerun), C157_cover (rerun), P156x (rerun) |
| H2: S137, S139 | 6 | 0 | P159 (rerun), L160 (rerun), P161 (rerun), P161_13 (rerun), P161_2 (rerun), P161_2x (rerun) |
| H2: S140, S149 | 1 | 0 | P162 (rerun) |
| H2: S150 | 5 | 0 | P172_1 (rerun), P172_c2 (rerun), P172_o2 (rerun), P172_c3 (rerun), P172_o3 (rerun) |

Statements without a computational obligation (analytic in the paper): S60, S98, S126 (proved, notes/S126_POLYTOPE.md),
S133, Corollary S135 (combination), S136, S149. Open analytic premise ids of the verified rows: S78-S109 (decoupled criteria
and box constants), S99-GENERATORS (the list (a)-(d)), Lemma S99 (d) formula (checked against the letter blocks),
and the attainment of the forms (Theorem S53).

Open computational obligations for S151: 39 of the 62 lines (H1 is closed). The largest groups are S135's transport and
kinds (C157_*, L147-L152; the kind (d) rows C157_d2 and C157_d1 are the core of Priority C), S90-S92 (P112-P114) and S150
(P172_*). The 682-state automaton cover of the words is reused as stated; the nonnegativity of the covered words is what these
rows provide.

Next order: (1) C157_d2 (exit letters; needs Lemma S127 transport, Proposition S132 kind (e) and the B_s domain, with
c_kp >= x_8 now checked), (2) C157_d1 with the coverage (C157_d1bnb, C157_cover, P156x), (3) S131/S132 (C157_b4, btop, cb3,
cb12, cpre, e) by a shared transport lemma, (4) S90-S92, S137-S140, S150.
