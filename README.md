# Exact loading thresholds in Lean 4: Theorems 5, 7 and 18 to 25 of the enzyme-loading paper

Paper: S. Kaneko, *Half saturation, composition and phosphatase sharing: exact loading thresholds for the Jacobian determinant
sign in enzymatic cascades* (preprint v2.31, https://doi.org/10.5281/zenodo.24453096).  This branch contains Lean proofs of ten theorems of
the paper and nothing else.  The published version v2.31 (tag `v2.31`) does not depend on it.

The loading of an enzyme is the amount of its complexes divided by its free amount.  The Jacobian J at a positive steady state has the
*stable sign* when (-1)^r e_r(J) > 0 (r: rank of the stoichiometric matrix).  This is necessary, not sufficient, for local
exponential stability; the opposite sign gives a positive real eigenvalue, that is, an unstable state.

**The general criterion** (`EL.Gen.safe_of`, `EL.Gen.unsafe_of`).  For every network of chains of reversible enzymatic steps, whatever enzymes act
where, the question "which loading is safe" is reduced to a question about finitely many real numbers: a step bound and three rules.

**The theorems** are the ten statements `T5`, `T7`, `T18`, ..., `T25` at the end of `EnzymeLoadingLean/Statement.lean`; `EL.main` (`Core.lean`) proves all of them.

- 5: the n-site cycle, n >= 2: the safe loading is exactly 1/(n-1).
- 7: a forest of cycles in which every external enzyme acts on one tier: loading <= 1/W is safe if W > 0 and W >= n_t - 1 for all t.
- 18, 21, 24: two tiers with a shared phosphatase, a shared kinase, or both.
- 20: one phosphatase on every tier of a path of T >= 2 tiers (19: T = 3, the four forms).
- 22: one kinase on two tiers a < b of a path of T tiers.
- 23: one kinase on every tier of a path of T >= 2 tiers.
- 25: one kinase and one phosphatase on every tier of a path of T >= 3 tiers.

Theorems 18 to 25 give the exact safe loading 1/W* for all numbers of sites and all lengths of the path.  "Exact" means: every positive steady
state with all loadings <= 1/W* has the stable sign, and for every larger loading some positive steady state has a positive real eigenvalue.  All rates
and all flux directions are allowed.  The other results of the paper (section 9 of `PROOF.md`) are not formalized.

## Read it: one file

To know what is proved, read **`EnzymeLoadingLean/Statement.lean`** (about 390 lines) and nothing else.  It contains every definition that the statements use, except those of Mathlib, and the
statements themselves; everything else is proof and is checked by the machine.  `WordP` and `pv_word` in `OneP.lean` connect the threshold `W20` with the words
of Theorem 20 in the paper.

`tests/P52`, `P53` and `P57` compare networks with lists written by hand; `tests/P54`, `P56` and `P58` compute thresholds that the paper states.

How it is proved: `PROOF.md`.  What each file contains: `MODULES.md`.  There are no tables and no certificates.

## Check it

There are two ways.

**Everything** (needs [elan](https://github.com/leanprover/elan)):

    bash check.sh

downloads the part of Mathlib that is used, builds, and fails if the build fails, if a forbidden word (sorry, admit, native_decide, axiom, ...) occurs, if any declaration
uses an axiom other than propext, Classical.choice, Quot.sound, if a test does not behave as expected, or if a second kernel rejects `EL.main`.
The build output is in `build.log`.  `NOFETCH=1 bash check.sh` skips the download.

**Only the proof, without Lean and Mathlib**: put the file `main.export.xz` next to this file and run

    bash second_kernel.sh

It checks `EL.main` and everything it uses, Mathlib included, with [nanoda](https://github.com/ammkrn/nanoda_lib), a kernel written independently in Rust.  `nanoda_bin` is
looked for in the search path and in the Lean toolchain (Lean 4.36 contains it).  This shows that the exported proof is right; that the exported definitions are
those of `Statement.lean` is shown by the first way, which makes the export itself.
The first way reproduces `main.export` byte for byte; its SHA-256 is
`04ddf487e57cc293cce9cca551c7da218d437d546d569a2721037adea8e2590d`.

## Time and size

| step | measured in December 2026, 2 cores |
|---|---|
| download of the used part of Mathlib | 2,749 files, 170 MB (all of Mathlib: 9,117 files, 458 MB) |
| disk space with Mathlib | 2.7 GB (all of Mathlib: 7.3 GB) |
| build, 28 modules, about 7,700 lines | 3 minutes, at most 3.3 GB of memory for one process |
| `check.sh` on a new clone, download included | 5 minutes |
| `second_kernel.sh` | 20 seconds |

## Use of AI

The proof was written by an AI system (Claude, Anthropic) under the direction of the author.  The kernel of Lean checks the proof; whether
the definitions say what the paper says has to be judged by a reader, and "Read it" lists the definitions for this purpose.
