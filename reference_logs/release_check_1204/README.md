# v2.12 runs, 2026-12-04 (Proposition S124: P146a_par, P146a, P146b_c2, P146b_top, P146b_j1)

- `gen_core_bt1.log`, `gen_core_bj1.log`, `gen_core_a1.log`: `generators/gen_v212_core_s1.py --row ...` (314 s, 1,361 s,
  668 s), which wrote `certificates/core_bt1.json`, `core_bj1.json`, `core_a1.json`; no failure.
- `verify_incremental.log`: `verify.py --certificates --mode incremental`: the 17 results of v2.11 reused, the new
  verifiers `verify_core_b23` (606 s), `verify_core_a1` (676 s), `verify_core_bt1` (232 s), `verify_core_bj1` (1,049 s) and
  `verify_premises` run; 21 of 21 passed. `verify_incremental_premises.log`: the rerun after the section S64 was added.
  `RUN.json` is the record read by `review/ledger.py`; `ledger.log`: 27 / 10 / 78 / 1.
- Negative tests (harness tests/dmg.py, damaged lines must be executed): `test_premises.log` 15/15; `test_core_b23.log`
  11/12 (the twelfth, R1 = 0 in place of rho_bar, is a stronger true statement, class A; removed from the suite);
  `test_core_s1.log` 16/18 and `test_core_s1_rerun.log` 2/2 (an expected message updated; a case moved to representatives
  that contain a Bj1x case, class B); `test_core_t23_new_case.log` (the v2.11 class-C damage placed in lib/c23t.py:
  rejected); `test_ledger.log` 21/21; `test_runner.log` 0 failures.
- `classify_v211_misses.py`/`.log`: the two other v2.11 misses of P145_c2 (theta sign reversed, |c| constant x 100) as exact
  coefficient tests on all 12,096 rows x 32 cases: no failure, so both damaged statements hold (class A). The first miss
  (roles exchanged in lib/c23.py) was NOT EXERCISED under the probe: the top tester does not run that code (class C).
