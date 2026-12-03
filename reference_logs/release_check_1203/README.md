# v2.10 runs, 2026-12-03 (P144)

- `verify_smoke.log`: `verify.py --certificates --mode smoke` (7 fast verifiers, isolated copy).
- `verify_certificates.log`: `verify.py --certificates --mode full --record-hashes`, 15 verifiers (adds `verify_core_d1.py`,
  Proposition S122, 1,829 s, and `verify_premises.py`). `RUN.json` is the record that `review/ledger.py` read.
- `verify_incremental.log`: `--mode incremental` right after: all 15 reused, outputs restored with their hashes;
  `ledger_after_incremental.log` gives the same counts.
- `ledger.log`: 116 needed obligations: 19 independent (new: `P144`), 10 / 80 / 7. `review/PREMISES.tsv` lists the
  analytic premises of P143 and P144 with their status.
- Negative tests rerun because their subject changed: `test_core_d1.log` (11, new), `test_ledger.log` (21; the P144
  chunk-log tests evaluate logs without the verifier run), `test_runner.log` (the slow verifiers left out of its runs).
