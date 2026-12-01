# v2.6 runs, 2026-12-02

- `verify_certificates.log`: `python3 review/verify.py --certificates`, 6 of 6 verifiers passed (Theorem 18; Theorem 7
  modules; composition identities on five networks; the shared-enzyme motifs of Proposition 11, Corollary 26 and
  Proposition 16; Section 7; the Theorem 18 regression). `RUN.json` is the run record that `review/ledger.py` read.
- `ledger.log`: `python3 review/ledger.py` after that run: 179 results (101 on hand proofs or numerical rows only);
  116 needed computational obligations: 12 verified independently, 10 rerun with command, output and exit status
  recorded, 85 rerun with the output recorded, 9 on the logs of the original runs; 17 logs rejected.
- `test_ledger.log` (19 cases), `test_modules.log` (15), `test_composition.log` (4), `test_shared.log` (15),
  `test_verifiers.log` (20), `test_runner.log` (6 + control): every damaged record, certificate, rule or code was
  rejected by a deliberate check.
