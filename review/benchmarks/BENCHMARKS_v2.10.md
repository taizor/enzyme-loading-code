# Benchmarks v2.10 (P144 / Proposition S122; verification modes)

Wall seconds measured here (2-core Linux machine, python-flint 0.9, two worker processes); "old" is the estimate in
checks.tsv (the original logs record no times).

| metric | v2.9 | v2.10 |
|---|---|---|
| independently verified proof obligations (of 116) | 18 | 19 (P144 added) |
| ledger: independent / rerun verified / rerun output only / original log only | 18 / 10 / 80 / 8 | 19 / 10 / 80 / 7 |

## P144

| | old (`code/ksp_core_d1b.py`, cascade of `ksp_d1b_certify.sh`) | new |
|---|---|---|
| U parts | 5,580 per parity class | 5,580, rebuilt from the database; closed under the mirror: 2,790 representatives |
| cases (U part x similarity) | 44,640 (4 classes x 11,160) | 22,320 representative cases (the partners follow by the exact mirror) |
| regions | Bj, then Bj1x, K3odd/K3even, Mix(Bj, K3; 3/4) | Bj 21,700, Bj1x 617, K3 3, Mix 0 |
| rho lower bound | (W - P'' + 2)^2 | W - P'' + 2 first (about 16 times cheaper per test), the square as last resort |
| time | 480 min (estimate) | search 1,554 s (after a 5-minute partial run, resumed); verification 1,829 s |
| certificate | log lines | `certificates/core_d1.json`: digest, representatives, non-Bj regions (620 entries) |
| negative tests | - | `tests/test_core_d1.py` (11) |

On the first 40 representatives the test has slack: exchanging the larger and smaller sided bounds, dropping the suffix
sum of Bj, enlarging the theta box fourfold or taking the other similarity sign all still pass (observations only).

## Verification modes

| mode | what runs | time |
|---|---|---|
| `--mode smoke` | the 7 fast verifiers in an isolated copy (review/out untouched, no RUN.json) | about 10 s |
| `--mode incremental` | every verifier whose script, files read under review/, interpreter and python-flint are unchanged since its last passing run is reused (outputs restored and re-hashed); the rest run | under 1 s when nothing changed (15 of 15 reused in release_check_1203) |
| `--mode full` | all 15 verifiers | about 72 min (core_d23 1,667 s, core_d1 1,829 s, the others about 12 min) |

The ledger accepts reused results (they carry the recorded output hashes); the full mode remains the check before a
public release.
