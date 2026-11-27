# Release check of 27 November 2026

Logs of the rows rerun for the second release check, each in a fresh working directory with no intermediate files
(two cores shared by two to four jobs, so the times are pessimistic):

- every row of Sections 2-4.10 and 5 in the tiers quick and standard (T4_*, T5_mod, T5_num, P9, P13_faces, T18_*,
  L64, C65, L66, S5_switch, C174_unsafe, FIG): all PASS;
- from the tier full: P169b_0, P169b_1, P135, P138, P140, P141: all PASS.

The rows of Section 4.11 in the tiers quick and standard were rerun for the first release check
(`reference_logs/release_check/`).

Added later on 27 November:

- `S5_cert` (the exact rational certificate of the MAPK switch): PASS.
- `P113_vert`, `P113_cert`, `P113_open`, after the acceptance tests of `P113_vert` (a diagnostic) and `P113_cert`
  were corrected, rerun with all builds in a fresh working directory: all PASS.
- The parts of the tier full that the first release check had not finished:
  - `P136_even.log`: Proposition 136 for the two parity classes with j even (T odd and T even), with the class logs in
    `out/`. Together with `reference_logs/release_check/P136.log` (j odd) all four classes end with
    "1636 U parts, 3272 cases; failing U parts 0, failing cases 0".
  - `P133_rest.log`: Proposition 133 for the domains j1n1 (K and P rows) and j1n2 (K and P rows). Together with
    `reference_logs/release_check/P133.log` (domain gen, both row families) all six combinations end with
    "1915 of 1915 distinct, 147920 cases: pass 147920; failing tails 0".
