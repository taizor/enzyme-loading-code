# Benchmarks v2.14 (unified transport lemma; exit generators; W* >= beta_main for even T)

| metric | v2.13 | v2.14 |
|---|---|---|
| ledger: independent / rerun verified / rerun output only / original log only (of 116) | 30 / 10 / 75 / 1 | 37 / 10 / 69 / 0 |
| new independent rows | - | L147, L149, L150, L152, P156x, C157_e, C157_d2 |
| verifiers | 22 | 24 (verify_transport, verify_exit) |
| S151 open computational obligations (dependency lines / unique ids) | 39 / 38 | 32 / 31 |
| S135 open unique obligations | 16 | 9 (C157_charts, b4, btop, cb3, cb12, cpre, d1, d1bnb, cover) |

## Transport (rows L147-L152, P156x)

| | archive | v2.14 |
|---|---|---|
| method | separate runs of ksp_transport.py per lemma and option (96, 88, 16 + 8, 48 + 44, 2 x 48 cases) and ksp_lemma117s.py | one table of 192 margins + the affine rule; every lemma a statement on the table |
| propagation | stated in the proofs | symbolic induction step, parities of the end sides by enumeration |
| P156x | command did not exercise the shrink (SHXLO/SHXHI only under DEFECT) | extra 1 proved on the D X side, epsilon = 0 exactly for one C0 letter per block |
| Lemma S125 | 4,286 cases | 4,286 cases; domain W + 1 >= 8 n_j X_{j-1} proved; leads > 0 checked |
| time | about 5 min | about 3 min |

## Exit generators (rows C157_e, C157_d2)

| | archive | v2.14 |
|---|---|---|
| evidence | C157_d2: original log only; estimate 240 min | exact coefficient tests, 24 configurations x 10 parts, kind (e) separately |
| configurations | 24 lines (d2_cases.txt) | the same 24 rebuilt; 3 have an impossible parity, 8 are duplicates (J1); coverage of every (j, s) proved, 5,021 regressions |
| time | 240 min (estimate) | 286 s (two workers) |

## Not reached (carried to v2.15)

C157_d1 (6 of 10 parts close in simple charts; 4 need finer charts), C157_d1bnb, C157_cover, C157_charts, kinds (b), (c)
(C157_b4, btop, cb3, cb12, cpre), S134-COMPLETE, S135-COMPLETE, premises S78-S109 and S99-GENERATORS, Bj classification lemma.
