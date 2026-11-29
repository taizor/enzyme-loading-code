# Release check of 29 November 2026 (evening): the stricter driver

`reproduce.py` was changed after the release check of the same day (`../release_check_1129/`):

- it stops if the working directory already exists (`--reuse` resumes in it on purpose);
- every command runs under `bash -e -o pipefail`, so a failure inside a loop, a `;` sequence or a pipe fails the row;
- each build row checks the counts it prints and tests that its output files exist and are nonempty (`test -s`).

`ksp_i_deadabs.py` and `ksp_i_split.py` now also check exactly, on the whole domain, the sign pattern and the order of
the parts that they select at sample points (Proposition 161, Step 2), and the rows `P161_2`, `P161_2x` and `L160`
require these lines.

To test the new driver against the existing rows, every row whose command contains a loop, a `;` sequence or a pipe in
the tiers quick and standard was run with it, together with the rows changed today, in two fresh working directories
(all build rows rebuilt from scratch in each):

- `L64`, `C65`, `L77`, `L90`, `L160`, `P161_13`, `P161_2`, `P161_2x`, `C157_b4`, `C157_cpre`, `C157_d1bnb`: all PASS
  (`report_rows.md`);
- `P131` (45 min) and `P132`: PASS (`report_P131_P132.md`).

All 12 build rows passed with the new acceptance tests in both directories. The other rows of the tiers quick and
standard are single commands or `&&` chains, for which `-e` and `pipefail` change nothing: the exit status of the row
was already required to be 0. The rows of the tier full were not rerun with the new driver (about 95 h); their commands
run the `ksp_*_certify.sh` drivers, whose exit status is that of their last command, as before.
