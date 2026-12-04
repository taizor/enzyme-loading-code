# v2.14 runs, 2026-12-04 (unified transport lemma; exit generators C157_e, C157_d2)

- `verify_incremental.log`: `verify.py --certificates --mode incremental`: the v2.13 results reused where inputs are
  unchanged; the new verifiers `verify_transport` (160 s) and `verify_exit` (286 s, two workers) run; 24 of 24 passed.
  `RUN.json` is the record read by `review/ledger.py`; `ledger.log`: 37 / 10 / 69 / 0 / 0. `s151_map.log`: 32 open
  dependency lines, 31 unique open obligation ids.
- Negative tests (tests/dmg.py, damaged lines must be executed): `test_transport.log` 8/8; `test_exit.log` 5/6, the sixth
  (every configuration declared feasible) was rejected but with another message than the test expected (a test-setup
  error, not a miss); expected message corrected, `test_exit_rerun.log` 1/1; `test_ledger.log` 21/21; `test_runner.log`
  0 failures.
- `explore_d1.py` / `explore_d1.log`: the exploration of row C157_d1 (non-exit letters) with the transport shrink and the
  domains beta_s, beta_j, beta_{j+1}, beta_0, last forms, beta_main: 6 of 10 (column, block) parts close in every
  configuration; last-175 K, last-181 K, last-247 U, last-255 U do not (run from review/ with lib on the path; not a proof).
  `probe_d1.py`: exact rational probe at actual paths (relative margins about 0.2 %).
