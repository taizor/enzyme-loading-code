# Phase B runs (v2.5), 2026-12-01 evening

- `verify_certificates.log`: `python3 review/verify.py --certificates`, 5 of 5 verifiers passed (Theorem 18, the module
  certificates of Theorem 7 by kernel determinants, the composition identities of Lemmas 8-10, Section 7, and the
  Theorem 18 regression); `RUN.json` is the run record that `review/ledger.py` read.
- `ledger.log`: `python3 review/ledger.py` after that run: 116 needed proof obligations; 8 verified independently,
  10 rerun with command, output and exit status recorded, 87 rerun with the output recorded (exit status or command not
  recorded in the log), 11 resting on the logs of the original runs; 17 logs rejected (start lines only, interrupted,
  another command, or pattern not met), see `review/EVIDENCE.tsv`.
- `test_ledger.log` (19 cases), `test_modules.log` (15), `test_composition.log` (4), `test_verifiers.log` (20),
  `test_runner.log` (6 + control): every damaged record, certificate or code was rejected.
