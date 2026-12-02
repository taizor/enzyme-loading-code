# Benchmarks v2.9 (Phase C3: P143 / Proposition S121)

Wall seconds measured here (2-core Linux machine, python-flint 0.9, two worker processes); the old figure is the estimate of
checks.tsv (the original logs record no times), a different kind of number.

| metric | v2.8 | v2.9 |
|---|---|---|
| independently verified proof obligations (of 116) | 17 | 18 (P143 added) |
| ledger: independent / rerun verified / rerun output only / original log only | 17 / 10 / 80 / 9 | 18 / 10 / 80 / 8 |

## P143

| | old (`code/ksp_core_d23.py`, three modes) | new |
|---|---|---|
| input | pickles of the build rows (`ksp_core_symd4_fl.pkl`, `ksp_lastcone_2.pkl`, ...) | `research/TIER_LETTER_DATABASE.json` and the C3D generators (certified) |
| tails / K rows / P rows | 12,960 / 3,384 / 3,384 | the same, rebuilt (43 s) |
| cases tested | 649,728 (K and P rows, 3 regions x 108,288 x 2) | 324,864 (K rows; the P rows by the exact mirror of Lemma S72) |
| lower bounds of rho used | fast path, then 1, Dn, RBm | none needed (all cases at rho >= 0) |
| time | 360 min (estimate in checks.tsv) | search (generator): 1,670 s; verification: 1,632 s (gen 17 min, j1n1 and j1n2 5 min each) |
| polynomial reuse | per row and similarity: compose of the whole row | 1,128 distinct parts in (a, c, W, m), each composed once per region; sign choices share all products |
| certificate | log lines | `certificates/core_d23.json` (0.6 kB: row digest, case counts, lower-bound exceptions = none) |
| code | 118 + 44 + 70 + 72 lines plus their dependencies | lib/core_d.py, c23.py, bilinear.py and the verifier: 496 lines |
| negative tests | - | 14 (tests/test_core_d23.py) |

Peak memory was not measured in this version. The full `verify.py --certificates` run now takes about 39 min (13 verifiers),
of which 27 min is `verify_core_d23.py`; `tests/test_runner.py` leaves it out of its runs.
