# For referees: what to run, and what each check depends on

The archive holds every script written during the research (`code/`, about 35,000 lines of Python) and the logs
of the original runs. A referee does not need to read or trust all of it. This folder gives

1. a **map** of which files each check actually uses (`PROOF_MAP.tsv`) and the role of every file (`FILES.tsv`);
2. **short runs** of the checks behind the main text (`verify.py --smoke`, `--main`);
3. **independent verifiers** (`verifiers/`): small programs that check stored certificates (`certificates/`, and
   the tables in `../data/`) in exact arithmetic, without any code of `code/`, together with negative tests
   (`tests/`) showing that damaged certificates are rejected.

Nothing here replaces or changes the proofs: the full archive and `../reproduce.py` remain the complete record.

## The map

`python3 review/proof_map.py` rebuilds both tables from the code. A file *uses* another when its code (comments
and docstrings excluded) imports it or names it; a check uses the files of its command, what they use, and the
files of the checks it needs. This over-approximates (a name that is never opened still counts).

| Role (`FILES.tsv`) | Files | Python lines | Meaning |
| --- | --- | --- | --- |
| proof | 173 | 10,800 | used by at least one exact check of `checks.tsv` (or by a build step that feeds one) |
| numerical | 45 | 2,300 | used only by numerical cross-checks and the figures; no proof depends on them |
| test | 2 | | driver tests |
| archived | 338 | 17,800 | named for a result in `SECTIONS.md`/`CHECKS.md`; used during the research, no check of its own |
| exploration | 110 | 3,500 | neither used by a check nor named for a result: search and diagnostic scripts |

Each of the 119 exact checks uses a median of about 600 and at most about 1,300 lines of Python
(`PROOF_MAP.tsv`, column `python_lines`), so a referee who wants to audit one result reads that closure, not the
archive. The column `builds` lists the build steps a check needs (detected from the files it reads).

Eight proof scripts reuse the definitions at the top of another script by executing that part of its source.
They now do so through `code/prefix_loader.py`, which checks that the markers delimiting the part occur exactly
once and writes the SHA-256 of the executed part into the log; the computation is unchanged.

## Short runs

```text
python3 review/verify.py --smoke          # 12 representative checks of the main text: about 2 minutes
python3 review/verify.py --main           # every exact check of the main text that runs in minutes: about 1.5 h
python3 review/verify.py --certificates   # the independent verifiers below: about 2 minutes
python3 review/verify.py --regenerate     # everything (python3 reproduce.py --tier full): about 100 CPU hours
python3 review/verify.py --only ID,ID     # chosen rows, with only the build steps they need
python3 review/tests/test_verifiers.py    # damaged certificates must be rejected (from review/)
python3 review/tests/test_runner.py       # a damaged setup must be rejected (from review/)
python3 review/ledger.py                  # the ledger of proof obligations
```

`--main` leaves out three checks of main-text results that take hours (`T5_conv`, convergence modules of
Theorem 7, 10 h; `P15_W7`, Proposition 16, 10 h; `C174_clamped`, Corollary 26, 2 h) and every check of Online
Resource 1. Measured times are on one core of a 2-core Linux machine.

## Independent verifiers

`python3 review/verify.py --certificates` runs every verifier listed in `VERIFIERS.json` under an audit hook
(`lib/audit_run.py`) and fails if a listed verifier is missing or an unlisted one is present, if no verifier runs,
if a verifier, certificate or model differs from the SHA-256 recorded in `VERIFIERS.json`, if a verifier reads any
file under `code/` or a file not declared as its input, or writes outside `review/out/`, and under `python -O`.
Every check of the verifiers raises an explicit exception (`lib/exact.py`), so none is removed by `-O`.
`tests/test_verifiers.py` damages tables and certificates (20 cases) and `tests/test_runner.py` damages the setup
(6 cases); each must be rejected by a deliberate check.

| Verifier | Result | Method | Time |
| --- | --- | --- | --- |
| `verify_theorem18.py` | Theorem 18 | the determinant rebuilt from the paper (`lib/motif18.py`: laws, kernel rows of Section 2 and 4.6, loading substitution, Cauchy–Binet); the 846 patterns enumerated and their coefficients recomputed (120 nonzero, 726 zero); tables S1 and S2 matched one to one (ids, monomials, formulas, vertex values, formula ids); shift invariance and affinity; 179 sign certificates (`certificates/theorem18.json`) checked as exact identities over three proved base inequalities; unsafe-side targets and the weight argument | 10 s |
| `verify_mapk.py` | Section 7, Table 4 | Krawczyk inclusion, disjoint positive boxes, Lyapunov diagonal dominance, inertia by exact LDLᵀ, saddle loadings, equal affinities; `fractions` only | 2 s |
| `regress_theorem18_small.py` | regression, not a proof | the formulas against the full determinant of the networks (1,1), (2,1), (1,2), (2,2), built from the reactions, with positions from the flux ratios by the formulas of Section 2 (3,200 coefficients) | 85 s |

The generator of the sign certificates (`generators/gen_theorem18_certificates.py`) searches; the verifier does
not search and does not import the generator. The recomputed formulas agree with the table written by the original
program (`code/univ_coef.py`), which uses a different algorithm (a symbolic 4 × 4 determinant), so two independent
implementations give the same 120 formulas.

`LEDGER.tsv` (from `review/ledger.py`) gives the state of every proof obligation: ANALYTIC_PROOF,
INDEPENDENT_CERTIFICATE_VERIFIED, INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED (from the last verifier run),
ORIGINAL_REPRODUCTION_ONLY (rows of `checks.tsv` rerun from scratch with the original programs) and
REFERENCE_LOG_ONLY (only the logs of the original runs). Today 10 obligations are verified independently or by
hand (Theorem 18 and Section 7), 108 rest on reruns of the original programs and 11 on the original logs alone;
the archive as a whole is therefore **not** independently verified. `research/theorem18_structure.json` keeps the
patterns, formulas and critical equalities of Theorem 18 for later work on shorter proofs.

## What still needs the original programs

The module certificates of Theorem 7, the long checks of Propositions 16 and Corollary 26, and the proof of the safe side of
Theorem 25 (Online Resource 1, Section S3) are checked only by regenerating them with `code/`. Turning these into
stored certificates with small verifiers is work in progress; `PROOF_MAP.tsv` shows, for each, the files a reader
has to trust today.
