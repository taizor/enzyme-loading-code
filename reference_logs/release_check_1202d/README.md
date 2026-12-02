# v2.9 runs, 2026-12-02 (Phase C3: P143)

- `verify_certificates.log`: `python3 review/verify.py --certificates --record-hashes` with 13 verifiers (adds
  `verify_core_d23.py`: Proposition S121, 1,632 s). `RUN.json` is the record that `review/ledger.py` read.
- `ledger.log`: 116 needed computational obligations: 18 verified independently (new: `P143`), 10 rerun with command,
  output and exit status recorded, 80 rerun with the output recorded, 8 on original logs.
- Negative tests rerun because their subject changed: `test_core_d23.log` (14, new), `test_ledger.log` (21; the P143 log
  test now evaluates logs without the verifier run), `test_runner.log` (6 + control; the slow verifiers are left out of its
  runs). The other test suites test files that did not change since release_check_1202c (same SHA-256).
