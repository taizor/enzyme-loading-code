# Release check of 27 November 2026

Logs of the rows rerun for the second release check, each in a fresh working directory with no intermediate files
(two cores shared by two to four jobs, so the times are pessimistic):

- every row of Sections 2-4.10 and 5 in the tiers quick and standard (T4_*, T5_mod, T5_num, P9, P13_faces, T18_*,
  L64, C65, L66, S5_switch, C174_unsafe, FIG): all PASS;
- from the tier full: P169b_0, P169b_1, P135, P138, P140, P141: all PASS.

The rows of Section 4.11 in the tiers quick and standard were rerun for the first release check
(`reference_logs/release_check/`).
