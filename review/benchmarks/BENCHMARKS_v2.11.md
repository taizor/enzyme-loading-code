# Benchmarks v2.11 (Proposition S123: P145_par, P145_c2, P145)

Wall seconds measured here (2-core Linux machine, python-flint 0.9, two worker processes; parts of the runs shared the
cores with the negative tests); "old" is the estimate in checks.tsv.

| metric | v2.10 | v2.11 |
|---|---|---|
| independently verified proof obligations (of 116) | 19 | 22 (P145_par, P145_c2, P145) |
| ledger: independent / rerun verified / rerun output only / original log only | 19 / 10 / 80 / 7 | 22 / 10 / 79 / 5 |
| verifiers | 15 | 17 (verify_core_t23.py, verify_core_t1.py) |

## P145_par

| | old (`ksp_t1b_parcheck.py`) | new |
|---|---|---|
| claim | 8,000 random similarities | every length: S1 family (E, F) via Lemma S108, whole word (P, p) by the top-tier split |
| check | finite | symbolic steps + regression at 525 (sizes, j) (+ 150 with a two-tier S1, for P146a) |
| time | 1 min | < 1 s |

## P145_c2

| | old (`ksp_core_t23.py`) | new |
|---|---|---|
| rows | 12,096 K rows per region | 12,096 K rows, 12,096 P rows = their mirror images (exact) |
| cases | 3 x 387,072 on K rows; P rows by the K/P exchange (already in the old method) | 3 x 387,072 on K rows; the same exchange, applied once |
| test | bilinear test in (theta, rho) | one polynomial test hd A + hn B >= 0 (theta_{L-1} exact, no rho, no certificate) |
| time | 180 min (estimate) | 9,204 s (gen 2/3 of it; shared cores) |

## P145

| | old (`ksp_t1b_certify.sh`) | new |
|---|---|---|
| U parts | 9,960 per class (one per mirror pair) | 19,920 rebuilt, 9,960 mirror pairs (the same reduction, once) |
| cases | 19,920 per class, 79,680 | 79,680 representative cases (= 159,360 cases) |
| regions | Bj, K3odd/K3even, Bj1x, BL1x | Bj 77,991, BL1x 1,689, K3 0, Mix 0 |
| region size | 288 terms (N0, S0, S1) | 144 terms: prefix relaxation (Zt, D), proved by containment; about 5x faster per case |
| time | 600 min (estimate) | search 3,843 s; verification 3,671 s |
| certificate | log lines | `certificates/core_t1.json`: digest, representatives, cascade, non-Bj regions (1,689) |

Tried and not adopted: smaller regions B' <= B (dropping terms of B, valid since B - B' >= 0 coefficientwise) fail on
every pilot case, even dropping only the terms with N0; the coefficient test needs the exact cancellation between the
sided bound X' M and the matching terms of W. The per-f cache of v2.10 and an unbounded composition cache exhausted the
memory on the top family; the compositions are now kept in a bounded LRU cache (24 entries).

## Negative tests

| file | cases | result |
|---|---|---|
| tests/test_core_t23.py | 12 (mirror, letters, generator formula, corners, similarity closure, region facts, denominator, region, lead, exact test) | 12 rejected |
| tests/test_core_t1.py | 17 (mirror twice, missing class, cascade, ids, counts, denominator, numerator of theta, regions, cache reuse, ...) | 17 rejected |
| tests/test_premises.py | 10 (two-tier lower word, BL1x, parity of p, prefix narrowing, K3, sign rule, S112, S126) | 10 rejected |

Observations (slack, not soundness): on the first 96 K rows of region gen the test still passes with the roles of the
lead and c exchanged, with the sign of the theta term reversed and with the box constant of |c| multiplied by 100; these
damages were replaced by ones that the first rows detect (lead without the factor W, the theta-free part negated).

## Verification modes (v2.11)

`--mode incremental` reused the 15 results of v2.10 (lib/core_d.py, lib/c1.py, lib/c23.py are unchanged; the new code is
in core_t, c1t, c23t) and ran verify_core_t23 (9,209 s), verify_core_t1 (3,676 s) and verify_premises (1 s).
`--mode full` would take about 72 min + 3.6 h.
