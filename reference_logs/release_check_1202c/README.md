# v2.8 runs, 2026-12-02 (Phase C2)

- `verify_certificates.log`: `python3 review/verify.py --certificates` with the twelve verifiers (adds
  `verify_letter_algebra.py`, `verify_generator_cones.py`, `verify_levels.py`, `verify_prefix_end.py`,
  `verify_word_grammar.py`: Lemmas S55-S57 and the word coverage of Section S3, independently of `code/`). `RUN.json` is the
  record that `review/ledger.py` read.
- `ledger.log`: 116 needed computational obligations: 17 verified independently (new: `L77`, `L78`, `L79`), 10 rerun
  with command, output and exit status recorded, 80 rerun with the output recorded, 9 on original logs.
- Negative tests: `test_letters.log` (18, new), `test_ledger.log` (21), `test_phaseC.log` (15), `test_verifiers.log` (20),
  `test_runner.log` (6 + control), `test_modules.log` (15), `test_composition.log` (4), `test_shared.log` (15).
- No row of `checks.tsv` and no file of `code/` changed in v2.8, so no original program was rerun.
