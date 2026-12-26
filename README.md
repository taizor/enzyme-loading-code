# Exact loading thresholds in Lean 4: Theorems 5, 7 and 18 to 25 of the enzyme-loading paper

Paper: S. Kaneko, *Half saturation, composition and phosphatase sharing: exact loading thresholds for the Jacobian determinant
sign in enzymatic cascades* (preprint v2.31, https://doi.org/10.5281/zenodo.24453096).  This branch contains Lean proofs of ten theorems of
the paper and nothing else.  The published version v2.31 (tag `v2.31`) does not depend on it.

The loading of an enzyme is the amount of its complexes divided by its free amount.  The Jacobian J at a positive steady state has the
*stable sign* when (-1)^r e_r(J) > 0 (r: rank of the stoichiometric matrix).  This is necessary, not sufficient, for local
exponential stability; the opposite sign gives a positive real eigenvalue, that is, an unstable state.

**The general criterion** (`EL.Gen.safe_of`, `EL.Gen.unsafe_of`).  For every network of chains of reversible enzymatic steps, whatever enzymes act
where, the question "which loading is safe" is reduced to a question about finitely many real numbers: a step bound and three rules.

**The theorems.**

- `Theorem5`: the n-site cycle, n >= 2: the safe loading is exactly 1/(n-1).
- `Theorem7`: a forest of cycles in which every external enzyme acts on one tier: loading <= 1/W is safe if W > 0 and W >= n_t - 1 for all t.
- `Theorem18`, `Theorem21`, `Theorem24`: two tiers with a shared phosphatase, a shared kinase, or both.
- `Theorem20`: one phosphatase on every tier of a path of T >= 2 tiers (`Theorem19`: T = 3, the four forms).
- `TwoK.Theorem22`: one kinase on two tiers a < b of a path of T tiers.
- `AllK.Theorem23`: one kinase on every tier of a path of T >= 2 tiers.
- `Theorem25`: one kinase and one phosphatase on every tier of a path of T >= 3 tiers.

Theorems 18 to 25 give the exact safe loading 1/W* for all numbers of sites and all lengths of the path.

"Exact" means: every positive steady state with all loadings <= 1/W* has the stable sign, and for every larger loading some positive steady state
has a positive real eigenvalue.  All rates and all flux directions are allowed.  The other results of the paper (section 9 of `PROOF.md`) are not formalized.

## Check it

    lake exe cache get      # compiled Mathlib
    bash check.sh           # build, axioms, tests

`check.sh` writes the build output to `build.log`.  It fails if the build fails, if a forbidden word (sorry, admit, native_decide, axiom, ...)
occurs, if any declaration uses an axiom other than propext, Classical.choice, Quot.sound, or if a test does not behave as expected.

## Read it

What the theorems say is fixed by a few short definitions.  Read these:

1. `Network.lean`: reaction network, Jacobian, e_r, stable sign, loading;
2. `Gen.lean`, up to `Arch.Safe`: the networks; `Arch.Exact` in `GenUnsafe.lean`;
3. `pathAct` and `path` in `GenPath.lean`; `ext18`, `ext24`, `W18`, `W24` in `TwoThresholds.lean`; `W21` in
   `Corollaries.lean`; `netP` in `OneP.lean` and `W20` (with `qp`, `pv`, `alt`, `pr`, `root2`) in `OnePSafe.lean`; `ext22`, `net22`, `K22`, `W22` in `TwoK.lean`;
   `ext23`, `net23`, `BB`, `Bp`, `AA`, `KK`, `W23` in `AllK.lean`; `extKP`, `netKP` in `SafeSide.lean`;
4. `Arch.Drives`, `Arch.Forest` in `Forest.lean`;
5. `Path.lean` (the sequences and the root) and `Threshold.lean` (the forms and W* of Theorem 25).

`tests/P52`, `P53` and `P57` compare networks with lists written by hand; `tests/P54`, `P56` and `P58` compute thresholds that the paper states.
`WordP` and `pv_word` in `OneP.lean` connect `W20` with the words of Theorem 20.

How it is proved: `PROOF.md`.  What each file contains: `MODULES.md`.  There are no tables and no certificates.  Earlier proofs are in the branches
`lean-theorem25-short` (Theorems 5 and 25, with the clamped case of Theorem 5) and `lean-theorem25` (with certificates).

## Time

Building all 28 modules (about 8,000 lines) from zero, with compiled Mathlib present, takes about 6 minutes on a machine with 2 cores and
15 GB of memory (December 2026); the axiom audit and the tests take about one minute more.

## Use of AI

The proof was written by an AI system (Claude, Anthropic) under the direction of the author.  The kernel of Lean checks the proof; whether
the definitions say what the paper says has to be judged by a reader, and "Read it" lists the definitions for this purpose.
