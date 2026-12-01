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
python3 review/verify.py --certificates   # the independent verifiers below: under a minute
python3 review/verify.py --regenerate     # everything (python3 reproduce.py --tier full): about 100 CPU hours
python3 review/verify.py --only ID,ID     # chosen rows, with only the build steps they need
python3 review/tests/test_verifiers.py    # damaged certificates must be rejected
```

`--main` leaves out three checks of main-text results that take hours (`T5_conv`, convergence modules of
Theorem 7, 10 h; `P15_W7`, Proposition 16, 10 h; `C174_clamped`, Corollary 26, 2 h) and every check of Online
Resource 1. Measured times are on one core of a 2-core Linux machine.

## Independent verifiers

| Verifier | Result | What the certificate gives | What is checked here |
| --- | --- | --- | --- |
| `verify_mapk.py` | Section 7, Table 4 (both rate-constant sets) | centres, radius, preconditioners R, matrices H | Krawczyk inclusion, disjoint positive boxes, Lyapunov diagonal dominance on the boxes, inertia of H by exact LDLᵀ, saddle loadings, equal affinities; `fractions` only |
| `verify_theorem18_hull.py` | Theorem 18, safe side, last step | the 120 universal formulas and the 179 hull vertex values (`data/supp_S1_*`, `supp_S2_*`) | each formula is affine in each position; the vertex values are exactly those of the formulas on the position box; each vertex value is ≥ 0 for all W ≥ max(a, W_rr) by an explicit nonnegative-coefficient certificate found here |

## What still needs the original programs

The correctness of the universal formulas themselves (that each is the coefficient of the determinant), the module
certificates of Theorem 7, the long checks of Propositions 16 and Corollary 26, and the proof of the safe side of
Theorem 25 (Online Resource 1, Section S3) are checked only by regenerating them with `code/`. Turning these into
stored certificates with small verifiers is work in progress; `PROOF_MAP.tsv` shows, for each, the files a reader
has to trust today.
