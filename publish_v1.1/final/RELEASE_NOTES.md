Lean 4 proofs for two preprints on enzyme loading.

**New: any pattern of enzyme sharing** (`EL.graphs`), for *Which patterns of enzyme sharing allow several steady states? Exact occupancy thresholds from the circuits of the sharing graph* (https://doi.org/10.5281/zenodo.25777513). Any number of substrates, each with two enzymes that may be shared in any way:

- the exact combinations of bounds, one for each enzyme, that guarantee the stable sign (Theorem 1), and the exact common bound (Theorem 2);
- forests, circuits of any length, substrates with the same two enzymes, and a condition in terms of total amounts.

Read `EnzymeLoadingLean/GraphStatement.lean` (113 lines); section 13 of `PROOF.md` explains the proof. The statements on the number of steady states, irreversible catalysis and the bistable example of that paper are not formalized.

**Unchanged: the 27 statements** (`EL.main`) for *Half saturation, composition and phosphatase sharing* (v2.31, https://doi.org/10.5281/zenodo.24453096). The exported proof `main.export` is the same as in version 1.0.0.

Axioms: propext, Classical.choice, Quot.sound. Up to the threshold every positive steady state has the sign of the Jacobian that local exponential stability requires (necessary, not sufficient).

**Check it.** `bash check.sh` downloads the used part of Mathlib (170 MB), builds, audits the axioms, runs 24 tests and checks both exported proofs with a second, independent kernel (nanoda). With `main.export.xz` and `graphs.export.xz` from this release, `bash second_kernel.sh` checks the proofs without the Lean sources and Mathlib.

The proofs were written by an AI system (Claude, Anthropic) under the direction of the author and are checked by the Lean kernel.

Archived on Zenodo: https://doi.org/10.5281/zenodo.25777585
