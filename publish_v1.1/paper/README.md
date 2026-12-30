# Which patterns of enzyme sharing allow several steady states? Exact occupancy thresholds from the circuits of the sharing graph

Shigeo Kaneko (independent researcher, Saitama, Japan; ORCID 0009-0008-3403-3659).  Version 1.0, @DATE@.  Preprint, not peer reviewed.
DOI: https://doi.org/@PAPERDOI@

## Files

| file | content |
|---|---|
| `enzyme_sharing_graph.tex`, `figures/fig1.pdf` | source of the paper; build with `latexmk -pdf enzyme_sharing_graph.tex` |
| `scripts/certify_example.py` | the computer-assisted proof of Section 3 and Appendix A: three steady states and their stability; ends with `ALL CHECKS PASSED` and exit code 0 (a few seconds) |
| `scripts/example_circuit.py` | the same example in floating-point numbers, the second example, and values of W* = omega* - 1 |
| `scripts/irreversible_check.py` | numerical check of the construction for irreversible catalysis (Theorem 9): wrong signs slightly above the threshold |
| `scripts/species_reaction_graph_check.py` | the criterion for the species-reaction graph of Remark 7 for small sharing graphs |
| `scripts/make_figure.py` | Figure 1 |

Only `certify_example.py` is part of a proof.  The other scripts are illustrations and checks.

    pip install -r requirements.txt
    python3 scripts/certify_example.py

## Formal proofs

Theorems 1 and 2 and the other statements listed in Section 5 of the paper are proved in Lean 4: https://doi.org/@LEANDOI@ (the same as the tag `lean-v1.1.0` of https://github.com/taizor/enzyme-loading-code).  Read `GraphStatement.lean` there; the theorem is `EL.graphs`.

## Licences

Scripts: MIT (`LICENSE`).  Paper (text and figure): CC BY 4.0.

## Use of AI

AI systems were used in the research, the proofs, the code and the text, as described in the paper.  The author directed the work and is responsible for the content.
