# Enzyme loading and phosphatase sharing — code and certificates

This archive accompanies the paper

> Shigeo Kaneko, *Half saturation, composition and phosphatase sharing: exact loading thresholds for the Jacobian determinant sign in enzymatic cascades*, manuscript (2026).

The paper (PDF and LaTeX sources) and this code archive are prepared for deposit together in one Zenodo record. The record is not yet published: on 2026-12-13 the intended version DOI 10.5281/zenodo.24453096 was not registered at DataCite and did not resolve. Once the record is published, its version DOI identifies this version of the archive and its concept DOI all versions; both will be stated here and in CITATION.cff.

It contains the scripts behind the computer-assisted steps of Section S3 of the paper (kinase and phosphatase together), whose main result is the safe side of the two-enzyme law for every number of tiers (Theorem S151 [main text: Theorem 25]), together with a driver that reruns every step from scratch and compares its output with the expected one.

Every check used in a proof is exact: coefficient tests of polynomials with integer or rational coefficients (sympy, python-flint), exact linear algebra, and exact enumeration. A few rows are numerical checks quoted in the text; they are marked "numerical check" in the table and are not used in any proof.

## For referees

`review/README_REFEREE.md` gives the short path: a map of the files each check uses (`review/PROOF_MAP.tsv`,
`review/FILES.tsv`), runs of the checks behind the main text that take minutes (`python3 review/verify.py --smoke`,
`--main`), and independent verifiers of stored certificates that use no code of `code/`
(`python3 review/verify.py --certificates`). Since v2.5 the module certificates of Theorem 7 (rows `T5_mod`, `T5_conv`),
and since v2.6 Proposition 11, the safe side of Corollary 26 and Proposition 16 (rows `P9`, `P9_scope`, `C174_clamped`,
`P15_W7`), and since v2.7 the unsafe side of Corollary 26 and the domain conditions of Propositions S122-S123
(`C174_unsafe`, `P144_dom`), and since v2.8 Lemmas S55-S57 (`L77`, `L78`, `L79`: vertex letters, generator cones,
levels, open end), since v2.9 Proposition S121 (`P143`), since v2.10 Proposition S122 (`P144`) since v2.11 Proposition S123 (`P145_par`, `P145_c2`, `P145`) and since v2.12 Proposition S124 (`P146a_par`, `P146a`, `P146b_c2`, `P146b_top`, `P146b_j1`), since v2.13 Proposition S59 (`P81`) and the short paths (`T173`), since v2.14 the transport lemmas S125, S127, S128, S130 (`L147`, `L149`, `L150`, `L152`, `P156x`) and the exit generators of Propositions S132 and S134 (`C157_e`, `C157_d2`), since v2.16 the non-exit letters of Proposition S134 (`C157_d1`, replacing `C157_d1bnb` and `C157_cover`) and since v2.17 kinds (b) and (c) of Proposition S131 (`C157_b4`, `C157_btop`, `C157_cb3`, `C157_cb12`, `C157_cpre`, `C157_charts`), are also proved by a second, much smaller method (a general kernel reduction, determinants of size at most 6
and a vertex check; minutes instead of hours), and `review/STATEMENTS.tsv`, `review/OBLIGATIONS.tsv` and
`review/EVIDENCE.tsv` give the state of every result and obligation, counting a log only if it is complete and passes
its pattern.

## Quick start

```
python3 -m venv venv && . venv/bin/activate      # Python 3.13 was used; 3.11 or later should work
pip install -r requirements.txt
python3 reproduce.py                               # tier "quick"
python3 reproduce.py --tier standard               # adds the checks that take up to about an hour each
python3 reproduce.py --tier full                   # adds the long cascades (see the timings below)
python3 reproduce.py --only P166,P167              # selected checks (the build steps, about 20 min, are always run first)
python3 reproduce.py --list                        # the table of checks
```

Each row may run for the larger of 6 h and three times its estimate in `checks.tsv` (`--timeout SECONDS` sets one limit for all rows instead), so `--tier full` needs no extra option. `--reuse` resumes only in a working directory made from the same version of the archive: `reproduce.py` writes a SHA-256 over `checks.tsv`, `code/` and `data/` into `RELEASE_STAMP` and refuses a directory whose stamp differs.

`reproduce.py` copies `code/` (and the small files in `data/`) into a fresh working directory (`work/` by default; change it with `--work DIR`), regenerates every intermediate file, runs the selected rows of `checks.tsv` in order, and prints PASS or FAIL for each. Logs go to `work/logs/<id>.log` and a summary to `work/report.md`. Files written by the long cascades go to `work/out/`. Nothing in the repository itself is modified.

A row passes when its command exits normally and its output matches the row's `expect` pattern (terms joined by `&&`; a term starting with `!` must not occur). The patterns are the verdict lines of the scripts, for example `cases: 150 failing: []` for Proposition S143. Commands run under `bash -e -o pipefail`, so a failing step inside a loop, a `;` sequence or a pipe (for example `... | tail -n 1`) fails the row. Each build row also tests that its output files exist and are nonempty (`test -s`) and checks the counts it prints. If the working directory already exists, the driver stops rather than reuse files of an earlier run; pass `--reuse` to resume a long run in it on purpose. The driver also refuses a pattern that names no verdict (such as `.`), and the patterns of the long cascades require the verdict line of every parity class, mode or chunk with its expected count of cases. In the cascades, `ksp_k3b_merge.py` stops with an error unless every later record covers only keys of the first, full record, and every key has exactly two similarity entries (an empty list is refused). Every cascade driver (`ksp_*_certify.sh`, `ksp_dk2_chunks.sh`, `ksp_certify_classes.sh`, `ksp_transG_pre.sh`) runs under `set -eo pipefail` itself, so it stops at a failing step also when it is started on its own, and the chunk runners skip a chunk on resume only if its log ends with `failing U parts 0, failing cases 0`. `code/driver_negative_tests.sh` (row `DRV_neg`) tests these refusals with artificial records and stub scripts.

## What is checked

`checks.tsv` has one row per check: an id, the results of the paper it supports, a tier, an estimated time in minutes (one core; measured in the release check, see below), the build steps it needs, the shell command, and the expected pattern. `CHECKS.md` shows the same table with the result numbers of the paper. The result numbers in the scripts' docstrings and comments are those of the working draft; `CONCORDANCE.md` converts them.

| Part of the proof | Results (numbering of the paper) | Rows |
| --- | --- | --- |
| §2: n-site cycles | Thm 5 | `T4_kernel`, `T4_rates` |
| §3: composition | Thm 7, Lemmas 8–10, Prop 11 | `T5_mod`, `T5_conv`, `T5_num`, `P9` |
| §4.2–4.5: two mechanisms, sharp thresholds | Thms 13, 14; Props 15, 16 | `P13_faces`, `P15_W7` |
| §4.7: the threshold law for all cycle sizes | Thm 18 | `T18_*` |
| §S2: a kinase on every tier | Lemmas S43, S45; Cor S44 | `L64`, `C65`, `L66` |
| §7: the MAPK switch | Cor 26 | `S5_switch`, `C174_unsafe`, `C174_clamped` |
| Figures 3, 4 and 6 | | `FIG` |
| §S3.2–S3.4: letters, generators, tails (builds) | Lemmas S55, S66; Props S67, S77 | `B_*` |
| §S3.5: words that rise at tier L − 1 | Thms S74, S76; Props S81–S83; Thms S84, S85; Props S86, S87; Thm S88 | `T96`, `T98`, `P103_*`, `P105`, `T106`, `T107`, `P108`, `P109` |
| §S3.6: words that rise at tier L − 2 | Lemma S89; Props S90–S92 | `L111`, `P112_*`, `P113_*`, `P114_*` |
| §S3.8: the core (decoupled criterion) | Lemmas S101, S103, S115, S120; Props S109–S111, S113, S114, S116, S118, S119, S121–S124 | `L123`, `L125`, `P131`–`P146*`, `L137`, `L142` |
| §S3.8: the inclusion (B) | Lemmas S125, S127–S130; Props S131, S132, S134; Cor S135 | `L147`, `L149`, `L150`, `L152`, `P156x`, `C157_*` |
| §S3.9: no rise, rise at tier 0 | Props S137, S139 | `P159`, `P161_*` |
| §S3.10: open starts | Lemmas S141, S143, S146; Props S144, S145, S147, S148 | `L163*`, `L165`, `P166`, `P167`, `L168_*`, `P169*`, `P170*` |
| §S3.11: short paths and Theorem S151 [main text: Theorem 25] | Prop S150; Thm S151 [main text: Theorem 25] | `P172_*`, `T173` |

## Timings and the release check

All rows of the tiers `quick` and `standard` were rerun on a Linux machine with two cores (Python 3.13.18, the versions in `requirements.txt`), in a fresh working directory with no intermediate files: the rows of Section S3 for the first release check (21 November 2026, `reference_logs/release_check/`) and the rows of Sections 2–4, S1, S2 and 7 for the second (27 November 2026, `reference_logs/release_check_1127/`). Every row passed, and the counts agree with those stated in the paper. The estimates in `checks.tsv` are the measured times of those runs (two to four jobs at a time, so somewhat pessimistic for one core alone). In total: builds about 20 min, `quick` about 3.5 h, `standard` about 6 h more.

A third release check (29 November 2026, `reference_logs/release_check_1129/`) added and ran the rows for the computer steps and numerical checks of Section S3 that had been named in the paper without a row of their own (Lemmas S55–S57, S61, S62, S64, S66, S68, S69, S72, S93, S95, S100, S138, S143, Propositions S58, S59, S91, S96, S97, S137, S139, S140, S142, S144, S148, Theorems S71 and S73, Corollary S105, and the 70 runs of Proposition S131 in `C157_cpre`), and the new rows `T4_unsafe` and `L6_7`; every row passed. The row `L160` proves the start ratios of Lemma S138(a) exactly (`ksp_i_y0_exact.py`); for the three-row letters 42, 43, 44 and 45, whose common ratio lies outside the hull for n_0 ≥ 2, it checks Lemma S138(a) with one ratio per lead row and Proposition S139, Steps 1–3, for these four starts (`ksp_i_split.py`).

Of the tier `full` (about 95 h of CPU time by the estimates in `checks.tsv`), the release checks also reran Propositions S111, S113, S114, S116, S118, S119 and S147 completely; Propositions S111 and S114 were rerun in two sessions (`reference_logs/release_check/` for the domain gen and j odd, `reference_logs/release_check_1127/` for the rest). The rows rerun took far less than their estimates (Proposition S116: 8 min, Proposition S147(b): 18 min per parity), so the estimates of the other full rows, taken from the original runs, are probably pessimistic too. The other rows of the tier `full` were run when the results were found; their logs are in `reference_logs/original_runs/`. Their drivers (`ksp_k2_certify.sh`, `ksp_k3b_certify.sh`, `ksp_d1b_certify.sh`, `ksp_t1b_certify.sh`, `ksp_t1b2_certify.sh`, `ksp_dk2_certify.sh`, `ksp_dk2_chunks.sh`) write their records to `work/out/`; the last line of each log gives the number of U parts that still fail, which must be 0 (24 for Proposition S116, whose 24 exceptions are Propositions S118 and S119). **Rerun.** For Proposition S122 (`ksp_d1b_certify.sh`) and Proposition S123 (`ksp_t1b_certify.sh`), the archived logs of the parity classes even/even and odd/odd in `original_runs/core/` were written by an earlier version of the drivers, before the domains Bj1x and BL1x were added, and end with 72, 72, 208 and 140 failing U parts. These four classes were rerun with the final drivers on 29-30 November, in 8 strided chunks each (`code/ksp_certify_classes.sh`): no U part fails (`reference_logs/release_check_1130/`). The row `P15_W7` was corrected on 29 November: it ran all 16 flux patterns at W = 7, although the two fully reversed patterns are certified at W = 3 + sqrt 19 (their logs, `p31_W7_a.log` and `p31_W7_b.log`, do exactly this); the corrected command has not been rerun in full (it takes about 10 hours on one core and does not fit two copies in 8 GB of memory); on 30 November it was checked that it selects the 14 patterns at W = 7 and the 2 fully reversed patterns at W = 3 + sqrt 19, as the patterns of the row require.

A fourth release check (1 December 2026, `reference_logs/release_check_1201/`) reran, with the code of release v2.1, the rows whose scripts changed after release v1.1: the MAPK switch of Section 7 (`S5_switch`, `S5_cert`, `S5_thermo`, `S5_table`, `S5_sens`, `S5_sens_thermo`, `S5_sens_box`), the figures (`FIG`) and the driver tests (`DRV_neg`), after the twelve build rows; all 21 rows passed. On the same day (`reference_logs/release_check_1201b/`), the rows whose scripts now load another script's leading part through `code/prefix_loader.py` were rerun (12 rows with the build and needed rows), and the referee runs `review/verify.py --smoke` (12 rows) and `--main` (16 rows); all passed.

The transport tests of Lemmas S127–S130 and Proposition S134 need the options `EXTRA=R` and `DEFECT=1` of `ksp_transport.py`, as stated in the paper.

## Layout

- `reproduce.py` — the driver; `checks.tsv` — the table of checks.
- `code/` — the scripts, flat, as they are run (most of them read and write their intermediate files in the current directory). `code/diag_d/` holds the case lists of Propositions S131, S132 and S134 (Corollary S135), also in the form used in the original runs (`top_cases.txt`, `preh_cases.txt` with the driver `code/ksp_transG_pre.sh`, as named in the paper), their runner `run_lists.py`, the coverage audit and a few auxiliary checks.
- `data/` — small input files that are not regenerated: the forms of the family search (`ksp_family_T*_Q.txt`, used by `ksp_rule.py` for comparison) and the certificate file `ksp_uhull_cert.json` (re-checked by `ksp_uhull_verify.py` only when the regenerated pickle is absent). `counterexample_mapk_sharedP.json` holds the rate constants and the saddle state of the bistable MAPK switch of Section 7. `code/mapk_rational_certificate.py` (row `S5_cert`) certifies its three steady states in exact rational arithmetic; it was written by an AI system (ChatGPT, OpenAI) in an audit of an earlier draft and is archived unchanged apart from a header. `counterexample_mapk_thermo.json` is a thermodynamically consistent variant (all five cycle affinities exactly equal), made by `code/mapk_thermo_variant.py` and certified by the same script (row `S5_thermo`); it is the example of the paper (Table 4 by `code/mapk_table.py`, row `S5_table`; Fig. 6 by `code/fig_mapk_switch.py`, row `FIG`); the rows `S5_sens_thermo` and `S5_sens_box` test it under perturbations that keep every cycle affinity; `code/mapk_sensitivity.py` (row `S5_sens`) is a numerical test of the switch under random changes of the rate constants. `code/compose_split_check.py` (row `L6_split`) checks the identity behind the inductive invariant of Lemmas 8-10. `reference_logs/original_runs/working_runs/ksp_T2_01_unsafe.log` holds the integer weights of the unsafe side of Theorem S47 [main text: Theorem 24]. `code/prop9_multisite.py` (row `P9_scope`) is the exact rational steady state showing that Proposition 11 does not extend to multisite cycles at loading 1.
- `reference_logs/` — the logs of the two release checks, for comparison with your own run, and of the original runs.
- `SECTIONS.md` — for every result of Sections 2–4, S1, S2, S3.1, S3.2 and 7: the scripts used in the research and the rows of `checks.tsv` that rerun it.
- `reference_logs/original_runs/working_runs/` — console logs of the original runs of all sections (October–November 2026).
- `code/fig_*.py` — the figures of the paper that are plots (Figures 3, 4 and 6); Figures 1, 2 and 5 are diagrams drawn in the LaTeX source.
- `CONCORDANCE.md` — the numbering of the working draft (used in the scripts' comments and in the original logs) converted to the numbering of code release v1.1 (used in script docstrings and in the expected outputs), and that converted to the numbering of the paper (main text and Online Resource 1).

## Scope and limitations

- The checks cover every computer-assisted step of Section S3 and the main computer-assisted steps of Sections 2–4, S1, S2 and 7 (Theorems 5, 7 and 18, Propositions 11, 15 and 16, Lemmas S43 and S45, Corollaries S44 and 26, the MAPK switch). The other scripts of those sections are archived as they were run and listed in `SECTIONS.md`; most of them have not yet been rerun in a fresh environment, and some need intermediate files written by other scripts first.
- Several scripts take their sizes from a random generator with a fixed seed; the numerical checks quoted in the text used the seeds that are now the defaults.
- The tier `full` takes long. The cascades of Propositions S122–S124 were split into chunks in the original runs; the drivers (`ksp_*_certify.sh`, `ksp_dk2_chunks.sh`) accept a chunk index and count, so they can be run in parallel on several machines.

## Citation and licence

Please cite the paper and this archive (`CITATION.cff`). Code: MIT licence. Data files and logs: CC BY 4.0.

The computations, proofs and first draft were produced by the author in collaboration with an AI system (Claude, Anthropic), and checked as described in the paper.

## Integrity and version

`VERSION` names this release and the paper it belongs to. `MANIFEST.sha256` lists the SHA-256 checksum of every other file of the archive; `sha256sum -c MANIFEST.sha256` checks them.

The row `P113_vert` is a diagnostic that is not used in any proof: it applies the vertex test of Proposition S91 to the hull taken with the 48 coupled parts included, and its four vertices from coupled parts are expected to stay open. The 44 vertices of the proof are checked by the row `P113_cert`.
