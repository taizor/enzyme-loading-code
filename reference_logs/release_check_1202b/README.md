# v2.7 runs, 2026-12-02 (Phase C1)

- `verify_certificates.log`: `python3 review/verify.py --certificates` with the seven verifiers (adds `verify_phaseC.py`:
  root polytope, domain lemma, Corollary 26 composition and unsafe side, exterior transfer). `RUN.json` is the record
  that `review/ledger.py` read.
- `ledger.log`: 116 needed computational obligations: 14 verified independently (new: `P144_dom`, `C174_unsafe`),
  10 rerun with command, output and exit status recorded, 83 rerun with the output recorded, 9 on original logs.
- Negative tests: `test_ledger.log` (20), `test_modules.log` (15), `test_composition.log` (4), `test_shared.log` (15),
  `test_phaseC.log` (14), `test_verifiers.log` (20), `test_runner.log` (6 + control).
