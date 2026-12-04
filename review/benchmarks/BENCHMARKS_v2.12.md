# Benchmarks v2.12 (Proposition S124: P146a_par, P146a, P146b_c2, P146b_top, P146b_j1)

Wall seconds on the 2-core Linux machine (python-flint 0.9, two workers; some runs shared the cores). "old" is the estimate
in checks.tsv or the text.

| metric | v2.11 | v2.12 |
|---|---|---|
| independently verified proof obligations (of 116) | 22 | 27 (P146a_par, P146a, P146b_c2, P146b_top, P146b_j1) |
| ledger: independent / rerun verified / rerun output only / original log only | 22 / 10 / 79 / 5 | 27 / 10 / 78 / 1 |
| verifiers | 17 | 21 (verify_core_b23, verify_core_a1, verify_core_bt1, verify_core_bj1) |

## Proof obligations removed (mathematics)

| row | old | new |
|---|---|---|
| P146a_par | 8,000 random similarities | identity for every size: e1 = q_w = 0, P1'' = n_{j+2} + 1 (Lemma S108, k = 1) |
| P146a (C2)/(C3) | the tests of S123 cited | no computation: the two-tier similarity is the vertex p = plo = phi of the P145_c2 family at M = 0 |
| P146b similarities | hull of Lemma S108 | the two exact one-tier similarities |
| P146b theta, rho | exact rationals (stated) | Lemma S99 item 1 proved for every length; R1 >= rho_bar handled exactly (E1 >= 0, E0 >= 0) |

## Computation

| row | cases | regions (counts) | search | verification | old |
|---|---|---|---|---|---|
| P146a (C1) | 39,840 | Bj 39,129, BL1x 711 | 668 s | 676 s | (ksp_t1b2_certify.sh) |
| P146b_c2 | 580,608 (2 families x 3 regions x 12,096 x 8) | - | - | 606 s | (ksp_core_d23/t23, word K1) |
| P146b_top (C1) | 39,840 | Bj 38,862, Bj1x 132, BL1x 846 | 314 s | 232 s | (ksp_dk2_certify.sh) |
| P146b_j1 (C1) | 39,504 | Bj 38,526, Bj1x 978 | 1,361 s | 1,049 s | 25 h, 29 parts (16 chunks in checks.tsv) |

Separate effects for P146b_j1: (i) proof obligations: the similarity hull and the theta/rho bounds are replaced by exact
values, which removes the strip lemma (one test per case for (C2), two polynomials E0, E1 for a rho-dependent case);
(ii) region relaxation: the prefix relaxation (Zt, D) of v2.11 gives 7 variables instead of 9; (iii) speed: per case about
0.015 s (pilot, one core) against about 2.3 s per case implied by the archived estimate. The archive's 29 parts / 16 chunks
are replaced by case ids (U-part index in the sorted list, similarity): the verifier requires exactly 2 x 9,876 cases per
class, each once, and the certificate lists the 978 non-Bj cases.

## Negative tests (Priority D)

Harness `tests/dmg.py` (new): a source damage records its line range and the verifier runs under `tests/dmgrun.py`, a
sys.monitoring probe that also works in forked workers; a case counts only if the damaged lines ran and the verifier
failed deliberately with the expected message.

Classification of the v2.11 misses (P145_c2, region gen):

| damage | class | evidence |
|---|---|---|
| roles of lead and c exchanged (in lib/c23.py) | C: the damage was in Tester.row, which the top-tier tester (lib/c23t.TesterTop) does not run | probe: NOT EXERCISED; the same damage in lib/c23t.py is rejected (row 0 fails at the origin of the region) |
| sign of the theta term reversed | A: the damaged statement holds | exact coefficient tests of the damaged statement on all 12,096 K rows x 32 cases: no failure (4,814 s, release_check_1204/classify_v211_misses.py) |
| box constant of the |c| term x 100 | A: the damaged statement holds | the same run: no failure |

So the (C2) tests of P145_c2 in region gen hold for theta anywhere in [-theta_{L-1}, theta_{L-1}] and with the |c| term
weighted 100 times: they have a large slack, and neither change is a damage. Only the first miss pointed to a weakness of the
harness (class C), which tests/dmg.py now detects.

Found and classified in v2.12 (not used as negative tests, or corrected):

| damage | class | resolution |
|---|---|---|
| TOP2: plo moved alone | A: at M = 0, phi = plo, so the two-tier similarity remains a vertex | replaced by dropping the sign sigma = +1 |
| P146b_c2, tier j + 1: R1 tested at 0 instead of rho_bar | A: a stronger statement that holds on all 12,096 rows x 3 regions x 8 cases (exact run) | not a damage; recorded: the (C2) tests of this family hold for every R1 >= 0 |
| P146b_top: denominator with the wrong sign | rejected, by the identity check of theta added in v2.12 (C), before the region fact | expected message updated |
| P146b_j1: Bj1x replaced by Bj, first 30 representatives | B: no Bj1x case among them | the case now runs on representatives 1260-1289, which contain one |

| file | cases | result |
|---|---|---|
| tests/test_premises.py | 15 (TOP, S112, S126, S99, S64, SHORT, TOP2) | 15 rejected |
| tests/test_core_b23.py | 11 (+ the R1 = 0 case of the first run, class A) | 11 rejected |
| tests/test_core_s1.py | 18 | 16 in the first run; the two corrected cases rejected on rerun |
| tests/test_core_t23.py | + 1 (the class-C damage placed in lib/c23t.py) | rejected; the earlier 12 were rejected in v2.11 |
| tests/test_ledger.py, tests/test_runner.py | 21, 6 | passed |
