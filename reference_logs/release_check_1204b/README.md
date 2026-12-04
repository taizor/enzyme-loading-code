# v2.13 runs, 2026-12-04 (H1 for every length; Lemma S64 base; sided bounds; W* lower bounds; premise normalization)

- `verify_incremental.log`: `verify.py --certificates --mode incremental`: the v2.12 results reused where inputs are
  unchanged; the new verifier `verify_h1` (949 s) and the changed `verify_premises` run; 22 of 22 passed. `RUN.json` is
  the record read by `review/ledger.py`; `ledger.log`: 30 / 10 / 75 / 1 / 0.
- `verify_h1_standalone.log`: `verifiers/verify_h1.py` alone (726 s): SETUP (telescoping, block recursion, Fact 2,
  regression of forms), S112W, T173 (3->2 and 2->1 tiers, 17 closed one-tier letters), coverage of the 25 layouts to
  T <= 40, 408 comparisons.
- Negative tests (harness tests/dmg.py, damaged lines must be executed): `test_premises.log` 19/19 (S64 base: the
  binding of p* to H0 added after a class-C miss); `test_h1.log` 10/11: the miss, constant c of the two-tier law with
  + 1, is class A (the damaged statement still holds, so it is not a test of the verifier); replaced in the
  suite by the damage "c tripled", `test_h1_tripled.log` 1/1; `test_ledger.log` 21/21; `test_runner.log` 0 failures.
