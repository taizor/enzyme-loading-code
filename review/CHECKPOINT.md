# CHECKPOINT (v2.12: Proposition S124 = rows P146a_par, P146a, P146b_c2, P146b_top, P146b_j1; premises S99, S64)

Baseline v2.11 = 2744992, zip 7d0c7e47410dbfeda1c4153b5ec1630e866105bf1eb612b90587858b55c83162, manifest 3,158 entries:
verified (Gate 0). Ledger baseline 22/10/79/5.

| step | state | where |
|---|---|---|
| P146a_par | proved for every size: e1 = 0, P1'' = n_{j+2} + 1 (Lemma S108, k = 1), symbolic | verify_premises.py TOP2, notes/P146_SHORT.md |
| P146a (C2)/(C3) | inside P145_c2: the two-tier similarity is the vertex p = plo = phi of its family at M = 0 (symbolic) | TOP2 |
| P146a (C1) | 39,840 cases, Bj 39,129, BL1x 711, 0 failures; search 668 s, verification 676 s | gen_v212_core_s1.py --row P146a, verify_core_a1.py, certificates/core_a1.json |
| P146b tails | top family = P145 tails; tier-(j+1) family: twelve letters, 47,040 tails, 12,096 K = mirror(12,096 P), 19,752 U parts | lib/short.py |
| P146b_c2 | 580,608 cases (2 families x 3 regions x 12,096 x 8), exact one-tier similarities, theta exact, rho >= rho_bar; 606 s | verify_core_b23.py |
| P146b_top | 39,840 cases: Bj 38,862, Bj1x 132, BL1x 846; 314 s + 232 s | verify_core_bt1.py, certificates/core_bt1.json |
| P146b_j1 | 39,504 cases: Bj 38,526, Bj1x 978; 1,361 s + 1,049 s (archive estimate 25 h) | verify_core_bj1.py, certificates/core_bj1.json |
| premises | S99 item 1 (theta, rho box) for every length; S64 induction step for every n (296 letter-ray inequalities) | notes/S99_BOX.md, notes/S64_STEP.md |
| negative tests | harness tests/dmg.py: a source damage must be exercised (sys.monitoring probe); v2.11 misses classified | tests/, BENCHMARKS_v2.12.md |
| code layout | v2.11 modules unchanged (P143-P145 results reused); new: short, c1run | review/lib |

Restart: `python3 review/verify.py --certificates --mode incremental` (VERIFIERS.json hashes recorded), `python3 review/ledger.py`,
tests test_core_b23, test_core_s1, test_premises, test_core_t23, test_core_t1, test_ledger, test_runner.
Next: S134, S59, the remaining H2 classes, Theorem S151; hand-proof premises S64 base, S68 bookkeeping, S78, S109 box
constants, S112 last forms / S113, the generator list of S99.
