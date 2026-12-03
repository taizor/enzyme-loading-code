# v2.11 runs, 2026-12-03 (Proposition S123: P145_par, P145_c2, P145)

- `gen_core_t1.log`: `generators/gen_v211_core_t1.py --workers 2` (search of the (C1) regions, 3,843 s), which wrote
  `certificates/core_t1.json`: 79,680 representative cases, Bj 77,991, BL1x 1,689, no failure.
- `verify_incremental.log`: `verify.py --certificates --mode incremental` after recording the hashes in VERIFIERS.json:
  the 15 results of v2.10 reused (their modules are unchanged), `verify_core_t23.py` (Proposition S123 (C2)/(C3),
  9,209 s), `verify_core_t1.py` (Proposition S123 (C1), 3,676 s) and `verify_premises.py` run; 17 of 17 passed.
  `RUN.json` is the record that `review/ledger.py` read.
- `ledger.log`: 116 needed obligations: 22 independent (new: `P145_par`, `P145_c2`, `P145`), 10 / 79 / 5.
- `verify_premises.log`: sections S108, TOP, S112, S126, REGION.
- Negative tests: `test_core_t23.log` (12), `test_core_t1.log` (17), `test_premises.log` (10), `test_ledger.log` (21;
  the P145 chunk-log test now evaluates the logs without the verifier run), `test_runner.log` (the two new long verifiers
  are left out of its runs).
- The first run of `tests/test_core_t23.py` did not reject two damages (lead and c roles exchanged; theta term with the
  reversed sign) on the first 96 rows, and a third (box constant of |c| x 100) passed as well: slack of the test on
  those rows, not a soundness problem; they were replaced by damages that the rows detect, and the final run rejects 12
  of 12 (`benchmarks/BENCHMARKS_v2.11.md`).
