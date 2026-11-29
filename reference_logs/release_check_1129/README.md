# Release check of 29 November 2026

Rows added to `checks.tsv` for computer steps and numerical checks that the paper names but that had no row of their
own, each run once in a fresh working directory after all build rows had been rebuilt from scratch (two cores shared by
two jobs). Every row passed; each log here is the output of the row's command.

- Section 2-3: `T4_unsafe` (the states of the new proof of the unsafe side of Theorem 4 against the true Jacobian) and
  `L6_7` (the elimination identity of Lemmas 6 and 7 on random matrices).
- Section 4.11: `L77`, `L78`, `L79`, `L79_open`, `P80_mono`, `P81`, `L83`, `L84`, `L86`, `L88`, `L90`, `L91`, `T93`, `L94`,
  `T95`, `P113_num`, `L115`, `L117`, `P118`, `P119`, `L122`, `C127`, `P159_num`, `L160`, `P161`, `P162`, `P164`,
  `L165_oct`, `P166_num`, `P170`.
- Proposition 153: `C157_cpre`, the 70 runs of `ksp_transG_pre.sh` (kind (c), b = 1, j >= 2), with the run logs in
  `transGp/`: 70 of 70 pass.

The counts agree with the paper, except three numerical checks whose original arguments were not recorded; the paper
now states the counts of the archived commands: Proposition 161 (5,488 cases), Proposition 166 (423,549 cases, smallest
margin 0.17 when e_{j-1} > 0).

`L160` uses the new script `ksp_i_y0_exact.py`. It proves the location of the start ratio of Lemma 160(a) exactly for the
17 starts without three rows, and for the three-row letters 41 and 46. For the three-row letters 42, 43, 44 and 45 the
ratio fixed by the KU and PU rows lies outside the hull of H_0 and the two extra points once n_0 >= 2; the paper records
this step as open.

`driver_report.md` is the report of `reproduce.py --only ...` for the 28 rows of the tier quick above, run with all
build rows in a fresh working directory: 40 passed (12 builds and 28 rows), 0 failed. The four rows of the tier standard
(`L79_open`, `P161`, `P162`, `P164`) were run with the same commands in a fresh working directory after the builds.
