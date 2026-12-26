# Exact loading thresholds in Lean 4: Theorems 5 and 25 of the enzyme-loading paper

Paper: S. Kaneko, *Half saturation, composition and phosphatase sharing: exact loading thresholds for the Jacobian determinant
sign in enzymatic cascades* (preprint v2.31, https://doi.org/10.5281/zenodo.24453096).  This branch contains the Lean proofs of two
theorems of the paper and nothing else.  The published version v2.31 (tag `v2.31`) does not depend on it.

The loading of an enzyme is the amount of its complexes divided by its free amount.  The Jacobian J at a positive steady state has the
*stable sign* when (-1)^r e_r(J) > 0 (r: rank of the stoichiometric matrix).  This is necessary, not sufficient, for local
exponential stability; the opposite sign gives a positive real eigenvalue, that is, an unstable state.

**Theorem 5, the n-site cycle** (`EL.NSite.Theorem5`): for n >= 2 the safe loading is exactly 1/(n-1).

- every positive steady state with both loadings <= 1/(n-1) has the stable sign;
- for every lambda > 1/(n-1) some positive steady state with both loadings <= lambda has a positive real eigenvalue.

`EL.NSite.Theorem5_clamped`: with the kinase held fixed, a phosphatase loading <= 1/(n-1) is enough.

**Theorem 25, both enzymes on every tier** (`EL.Cascade.Theorem25`): for a cascade of T >= 3 tiers of any sizes n_t >= 1 in which the
kinase K and the phosphatase P act on every tier, the safe loading is exactly 1/W*, W* the largest root of explicit quadratic forms.

- `EL.Cascade.S151`: every positive steady state with all loadings <= 1/W* has the stable sign;
- `EL.Cascade.S54`: for every lambda > 1/W* some positive steady state with all loadings <= lambda has the opposite sign, and
  (`EL.Cascade.S54_unstable`) some such state has a positive real eigenvalue.

The hypotheses of S151 are satisfiable (`EL.Cascade.exists_state`).  All rates and all flux directions are allowed.
The other theorems of the paper are not formalized here.

## Check it

    lake exe cache get      # compiled Mathlib
    bash check.sh           # build, axioms, tests

`check.sh` writes the build output to `build.log`.  It fails if the build fails, if a forbidden word (sorry, admit, native_decide, axiom, ...) occurs, if any
declaration uses an axiom other than propext, Classical.choice, Quot.sound, or if a test does not behave as expected.

## Read it

What the theorem says is fixed by a few short definitions.  Read these:

1. `Network.lean`: reaction network, Jacobian, e_r, loading, `S151Statement`, `S54Statement`, `Theorem25Statement`;
2. `CascadeNet.lean`, up to `def cascade`: the species, reactions and enzymes of the cascade;
3. `Path.lean` (the sequences and the root) and `Threshold.lean` (the forms and W*).

`tests/P46_network_by_hand.lean` compares the network for T = 3, n = 1 with a list written by hand, and
`tests/P49_threshold_value.lean` proves W* = 3 + sqrt 19 for three single-site cycles.  `tests/P51_cycle_by_hand.lean` does the comparison for the 2-site cycle.

For Theorem 5 the network is `net 1 (fun _ => n)` (one tier), and the statements are at the end of `NSiteNet.lean`.

How it is proved: `PROOF.md`.  What each file contains: `MODULES.md`.

There are no tables and no certificates; every inequality is proved in the text of the files.  An earlier proof of the safe side with
about 230 modules of certificates is in the branch `lean-theorem25`; the reports of all phases are in `lean-phase01` to `lean-phase47`.

## Time

Building all 20 modules (about 4,500 lines) from zero, with compiled Mathlib present, takes about 3.5 minutes on a machine with 2 cores and
15 GB of memory (December 2026); the axiom audit and the tests take about one minute more.

## Use of AI

The proof was written by an AI system (Claude, Anthropic) under the direction of the author.  The kernel of Lean checks the proof; whether
the definitions say what the paper says has to be judged by a reader, and "Read it" lists the definitions for this purpose.
