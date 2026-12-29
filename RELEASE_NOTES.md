Lean 4 proofs of the theorems of the preprint *Half saturation, composition and phosphatase sharing: exact loading thresholds for the Jacobian determinant sign in enzymatic cascades* (v2.31, https://doi.org/10.5281/zenodo.24453096).

- Theorems 1, 5, 7, 12, 13, 14 and 18 to 25, Propositions 4 (the exact part), 11 and 15 to 17, Corollaries 6, 26 and 27, for all numbers of sites and all lengths of the path.
- One theorem, `EL.main`, proves all 27 statements. Axioms: propext, Classical.choice, Quot.sound. No tables, no certificates.
- To know what is proved, read one file: `EnzymeLoadingLean/Statement.lean` (about 600 lines). `PROOF.md` explains the proofs; its section 12 lists the differences from the paper and what is not formalized.

Up to the threshold every positive steady state has the sign of the Jacobian that local exponential stability requires (necessary, not sufficient). Above it there are steady states with a positive real eigenvalue.

**Check it.** `bash check.sh` downloads the used part of Mathlib (170 MB), builds (4 minutes on 2 cores), audits the axioms, runs 21 tests and checks the exported proof with a second, independent kernel (nanoda). With `main.export.xz` from this release, `bash second_kernel.sh` checks the proof without Lean sources and Mathlib in about 20 seconds.

The published version v2.31 is unchanged and does not depend on this release. The proofs were written by an AI system (Claude, Anthropic) under the direction of the author and are checked by the Lean kernel.

Archived on Zenodo: https://doi.org/10.5281/zenodo.25754836
