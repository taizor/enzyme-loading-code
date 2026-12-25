# Theorem 25 of the enzyme-loading paper, proved in Lean 4

Paper: S. Kaneko, *Half saturation, composition and phosphatase sharing: exact loading thresholds for the Jacobian determinant
sign in enzymatic cascades* (v2.31, Zenodo 10.5281/zenodo.24453096).  This branch contains the Lean proof of Theorem 25 and nothing
else.  The published version v2.31 (tag `v2.31`) does not depend on it.

    theorem EL.Cascade.Theorem25 : Theorem25Statement cascade

For a cascade of T >= 3 tiers of any sizes n_t >= 1 in which the kinase K and the phosphatase P act on every tier:

- **safe side** (`EL.Cascade.S151`): at every positive steady state with every enzyme loaded at most 1/W*, the Jacobian has the
  stable sign (-1)^r e_r(J) > 0;
- **unsafe side** (`EL.Cascade.S54`): for every lambda > 1/W* there are positive rates and a positive steady state with every enzyme
  loaded at most lambda and (-1)^r e_r(J) < 0.

W* is the largest root of explicit quadratic forms (Theorem 25).  The hypotheses of the safe side are satisfiable
(`EL.Cascade.exists_state`).  The stable sign is necessary, not sufficient, for local exponential stability.
The other theorems of the paper are not formalized here.

## Check it

    lake exe cache get      # compiled Mathlib
    bash check.sh           # build, axioms, tests

Needs about 14 GB of memory.  The modules are built one after the other where they are heavy; see "Time" below.
`check.sh` fails if the build fails, if a forbidden word (sorry, admit, native_decide, axiom, ...) occurs, if any
declaration uses an axiom other than propext, Classical.choice, Quot.sound, or if a test does not behave as expected.

## Read it

What the theorem says is fixed by a few short definitions.  Read these:

1. `Network.lean`: reaction network, Jacobian, e_r, loading, `S151Statement`, `S54Statement`, `Theorem25Statement`;
2. `CascadeNet.lean`, up to `def cascade`: the species, reactions and enzymes of the cascade;
3. `Path.lean`, `Theorem25Forms.lean`, `EvenForms.lean`, and `WstarT` in `BothG.lean`: the forms and W*.

`tests/P46_network_by_hand.lean` compares the network for T = 3, n = 1 with a list written by hand, and
`tests/P49_threshold_value.lean` proves W* = 3 + sqrt 19 for three single-site cycles.

How it is proved: `PROOF.md`.  What each file contains: `MODULES.md`.

The files with the names `...Data`, `...Cert...`, `...Check...` contain tables and their checks.  The tables were written by scripts;
the scripts are not needed for the proof, because the kernel checks the inequalities that the tables claim.  The scripts, the
earlier routes and the reports of all phases are in the branch `lean-phase45`.

## Time

@@TIME@@

## Use of AI

The proof was written by an AI system (Claude, Anthropic) under the direction of the author.  The kernel of Lean checks the proof; whether
the definitions say what the paper says has to be judged by a reader, and "Read it" lists the definitions for this purpose.
