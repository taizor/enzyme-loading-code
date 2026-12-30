# Exact loading thresholds in Lean 4: the theorems of two papers on enzyme loading

Archived version 1.1.0: https://doi.org/@LEANDOI@

**New in 1.1.0**: the formal proofs for the second paper, on enzyme sharing (`EL.graphs`).  `EL.main`, its proof and its exported proof are the same as in 1.0.0 (https://doi.org/10.5281/zenodo.25754836).

| paper | theorem | read | explanation |
|---|---|---|---|
| I (cascades) | `EL.main` | `EnzymeLoadingLean/Statement.lean` | `PROOF.md`, sections 1 to 12 |
| II (enzyme sharing) | `EL.graphs` | sections 1 and 2 of `Statement.lean`, then `EnzymeLoadingLean/GraphStatement.lean` | `PROOF.md`, sections 2, 3 and 13 |

- Paper I: S. Kaneko, *Half saturation, composition and phosphatase sharing: exact loading thresholds for the Jacobian determinant sign in enzymatic cascades* (preprint v2.31, https://doi.org/10.5281/zenodo.24453096).
- Paper II: S. Kaneko, *Which patterns of enzyme sharing allow several steady states? Exact occupancy thresholds from the circuits of the sharing graph* (preprint, https://doi.org/@PAPERDOI@).

For paper I the repository contains Lean proofs of the numbered theorems, propositions and corollaries of the main text that are statements about all networks of a kind, and nothing else.  The published version v2.31 of that paper (tag `v2.31`) does not depend on it.

The loading of an enzyme is the amount of its complexes divided by its free amount.  The Jacobian J at a positive steady state has the
*stable sign* when (-1)^r e_r(J) > 0 (r: rank of the stoichiometric matrix).  This is necessary, not sufficient, for local
exponential stability; the opposite sign gives a positive real eigenvalue, that is, an unstable state.

**The general criterion** (`EL.Gen.safe_of`, `EL.Gen.unsafe_of`).  For every network of chains of reversible enzymatic steps, whatever enzymes act
where, the question "which loading is safe" is reduced to a question about finitely many real numbers: a step bound and three rules.

**Paper I**: the 27 statements in section 5 at the end of `EnzymeLoadingLean/Statement.lean`; `EL.main` (`Core.lean`) proves all of them.

- 5: the n-site cycle, n >= 2: the safe loading is exactly 1/(n-1); with the kinase clamped, phosphatase loading <= 1/(n-1) is safe.
- 7: a forest of cycles in which every external enzyme acts on one tier: loading <= 1/W is safe if W > 0 and W >= n_t - 1 for all t.
- 18, 21, 24: two tiers with a shared phosphatase, a shared kinase, or both.  For 18 also the crossover: W_rr > a if and only if 2 n_up >= 3 n_down.
- 20: one phosphatase on every tier of a path of T >= 2 tiers (19: T = 3, the four forms).
- 22: one kinase on two tiers a < b of a path of T tiers.
- 23: one kinase on every tier of a path of T >= 2 tiers.
- 25: one kinase and one phosphatase on every tier of a path of T >= 3 tiers.

- 1: e_r(J) det X = kappa det(L X R) with kappa independent of the state (any network with the rank condition of the paper; the condition holds for every feed-forward network).
- Proposition 4: the dual and the 3-site cycle: exactly 1 and 1/2 (the numerical statements of the proposition are not included).
- Corollary 6: the n-site cycle with the affinity eta on every step: exactly 1/(n tanh(eta/4) - 1), or every loading.
- Proposition 11: a phosphatase shared by parallel cycles does not lower the threshold; for siblings W* = max(n_0 - 1, n_1 + n_2 - 1).  For all numbers of sites; the paper has single-site cycles.
- 12: parts with a certificate at 1/W, joined one after the other at one species each time, are safe at 1/W; the threshold is exact, the largest one of a module, if the network is connected
  (`T12M`; modules: one tier, twins, runs of tiers with one phosphatase).  `T12F` says this in the words of the paper: the graph of the modules is a forest.
- 13: with forward fluxes the threshold of Theorem 18 is exactly 1/a, a = n_1 (n_0 + 2) - 1, for all numbers of sites (the paper proves the unsafe side for all sizes and the safe side for six motifs).
- 14: wrong signs for every loading > 1/W_rev.
- Propositions 15 to 17: the values of Tables 1 and 3.
- Corollary 26: the MAPK cascade with one phosphatase on two tiers: exactly 1/7 (last two tiers) and 1/5 (first two).
- Corollary 27: one phosphatase on a run of L + 1 >= 2 tiers anywhere in a path (the paper: a pair) (`C27`), and in every forest of modules (`T12F`); `tests/P61` is a branched example.

Theorems 18 to 25 give the exact safe loading 1/W* for all numbers of sites and all lengths of the path.  "Exact" means: every positive steady
state with all loadings <= 1/W* has the stable sign, and for every larger loading some positive steady state has a positive real eigenvalue.  All rates
and all flux directions are allowed unless a statement says otherwise.  Section 12 of `PROOF.md` lists what is not formalized and where a statement differs from the one in the paper.

**Paper II**: any pattern of enzyme sharing, when every substrate (tier) has two enzymes that are not forms of substrates.  `EL.graphs` (`Graph.lean`) proves the 8 statements of `GraphStatement.lean`:

| statement | in paper II |
|---|---|
| `Loads` | Theorem 1: a bound for each enzyme (the formal unsafe side has loadings <= 1/W; Section 5 of the paper says why this is no loss) |
| `Sharing` | Theorem 2: one bound for all enzymes |
| `NoCircuit`, `AnyPattern`, `EvenCircuit` | Corollary 3 (a), (b), (c) |
| `SamePair` | Corollary 4 (a), first statement |
| `RingOfEnzymes` | the threshold of a single circuit |
| `Totals` | Corollary 8, the statement on the sign |

Not formalized: the statements on the number of steady states (they use a theorem of Conradi et al. 2017), irreversible catalysis, more intermediates, and the bistable example.

## Read it: one file for each paper

To know what is proved for paper I, read **`EnzymeLoadingLean/Statement.lean`** (about 600 lines) and nothing else; for paper II its sections 1 and 2 and **`GraphStatement.lean`** (113 lines).  It contains every definition that the statements use, except those of Mathlib, and the
statements themselves; everything else is proof and is checked by the machine.  `T20W` connects the threshold `W20` with the words
of Theorem 20 in the paper; `Sat` says that the hypotheses can be satisfied.

`tests/P52`, `P53`, `P57` and `P60` compare networks with lists written by hand; `tests/P54`, `P56`, `P58` and `P59` compute thresholds that the paper states.

How it is proved: `PROOF.md`.  What each file contains: `MODULES.md`.  There are no tables and no certificates.

## Check it

There are three ways.

**Everything** (needs [elan](https://github.com/leanprover/elan)):

    bash check.sh

downloads the part of Mathlib that is used, builds, and fails if the build fails, if a forbidden word (sorry, admit, native_decide, axiom, ...) occurs, if any declaration
uses an axiom other than propext, Classical.choice, Quot.sound, if a test does not behave as expected, or if a second kernel rejects `EL.main` or `EL.graphs`.
The build output is in `build.log`.  `NOFETCH=1 bash check.sh` skips the download.

**On GitHub**: the workflow `check` runs `check.sh` on a fresh machine and compares the hashes of the exported proofs with those below.

**Only the proof, without Lean and Mathlib**: put the files `main.export.xz` (paper I) and `graphs.export.xz` (paper II), or one of them, next to this file and run

    bash second_kernel.sh

It checks `EL.main` and `EL.graphs` and everything they use, Mathlib included, with [nanoda](https://github.com/ammkrn/nanoda_lib), a kernel written independently in Rust.  `nanoda_bin` is
looked for in the search path and in the Lean toolchain (Lean 4.36 contains it).  This shows that the exported proof is right; that the exported definitions are
those of `Statement.lean` and `GraphStatement.lean` is shown by the first way, which makes the export itself.
The first way reproduces the exports byte for byte.  Their SHA-256:

    b30ce68db8b3892fb9becc05db324f3efd320090d91c6402486f188e16c29c9f  main.export
    567cba99eda94f3a61549f351ced8c6728afc6b1b7e7a2a54edef5945f309255  graphs.export

## Time and size

| step | measured in December 2026, 2 cores |
|---|---|
| download of the used part of Mathlib | 2,750 files, 170 MB (all of Mathlib: 9,117 files, 458 MB) |
| disk space with Mathlib | 2.9 GB (all of Mathlib: 7.3 GB) |
| build, 40 modules, about 11,700 lines | 5 minutes, estimated from the line below (memory for one process: 3.3 GB at most in the previous version, not measured again) |
| `check.sh` on a new clone, download included | 9 minutes |
| `second_kernel.sh`, both proofs | 40 seconds |

## Use of AI

The proof was written by an AI system (Claude, Anthropic) under the direction of the author.  The kernel of Lean checks the proof; whether
the definitions say what the paper says has to be judged by a reader, and "Read it" lists the definitions for this purpose.
