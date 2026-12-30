# Modules

In logical order.

| file | lines | content |
|---|---|---|
| `Statement` | 597 | **all definitions and all statements**; the only file that has to be read to know what is proved. |
| `SignReduction` | 215 | the sign follows from a trivial kernel (`stable_of_kernel`). |
| `Gen` | 399 | the criterion, safe side (`propagate`, `safe_class`, `safe_of`). |
| `SignFlip` | 202 | a zero of e_r gives a state with the wrong sign (`exists_negative`); separation. |
| `Eigen` | 72 | a wrong sign gives a positive real eigenvalue. |
| `GenUnsafe` | 405 | the criterion, unsafe side (`unsafe_flux`, `unsafe_of`), `exact_of`. |
| `Compose` | 192 | **Theorem 12**: joining two parts at one species (`glue`; PROOF 3.1). |
| `Connect` | 213 | the unsafe side of a part gives the unsafe side of a connected network (`extend`; PROOF 3.4). |
| `GenPath` | 288 | the criterion on paths inside any network, with functions on the natural numbers. |
| `PathTest` | 93 | symmetry and scaling of the test, the largest root of a quadratic, small parameters. |
| `TwoTiers` | 262 | lemmas on one tier (`Sr`, `tier0`, `small_a`); the arithmetic and the unsafe tangent vectors of Theorem 24. |
| `TwoThresholds` | 248 | **Theorem 24**; the rules `Sr`, `Er`; normalization. |
| `Shared` | 758 | **what Theorems 18 to 23 have in common**: the numbers of the test, removing tiers, `Reach`, extending values to all tiers (PROOF 6, 7.1, 7.3). |
| `OnePSafe` | 549 | the safe side of Theorem 20 (PROOF 6). |
| `OneP` | 273 | **Theorems 19, 20**; the unsafe side; the words of the paper. |
| `AllKSafe` | 494 | the safe side of Theorem 23 (PROOF 6). |
| `AllK` | 296 | **Theorem 23**. |
| `TwoKSafe` | 404 | the safe side of Theorem 22 on the span (PROOF 7.2). |
| `TwoK` | 288 | **Theorem 22**. |
| `Corollaries` | 60 | **Theorems 18, 21**. |
| `Modules` | 394 | one tier, twins, runs with one phosphatase; exact thresholds of composed networks (`Theorem12_modules`). |
| `Forest` | 119 | **Theorems 7 and 12 for forests of modules** (PROOF 3.3). |
| `Clamped` | 121 | the criterion with one enzyme clamped; **Theorem 5, last sentence** (PROOF 3.7). |
| `Direction` | 345 | flux directions; **Theorem 13** (PROOF 8.1, 8.2). |
| `Affinity` | 333 | the affinity of a step; **Corollary 6** (PROOF 8.3). |
| `Path` | 146 | path products, weighted sums, the sequences Pi, d, c, the root W*(beta, delta). |
| `FormsXY` | 300 | the forms of Theorem 25 with the coefficients X, Y; `forms_of_ge`. |
| `Envelope` | 220 | the envelope of the tiers (PROOF 5.2). |
| `ShortCore` | 473 | the chain and the final cases (PROOF 5.3, 5.4). |
| `SafeSide` | 212 | the safe side of Theorem 25 (PROOF 5.1). |
| `SharpChain` | 197 | the amplification along the path (PROOF 5.5). |
| `Sharp` | 341 | **Theorem 25**. |
| `OneTier` | 83 | **Theorem 5**; the hypotheses can be satisfied (`Sat`). |
| `Applications` | 214 | **Propositions 4, 11, 15 to 17, Theorem 14, Corollaries 26, 27**. |
| `Linear` | 142 | **Theorem 1** (PROOF 9). |
| `Rank` | 115 | the rank condition of Theorem 1 (PROOF 9). |
| `Core` | 24 | **`EL.main`**: all statements are proved. |
| `GraphStatement` | 113 | definitions and statements for any pattern of sharing (the paper on enzyme sharing). |
| `Loads` | 561 | the general criterion of `Gen`, `GenUnsafe` and `Connect` with a bound for each enzyme; the same proofs with W f in place of W (PROOF 13.0). |
| `Graph` | 928 | **`EL.graphs`**: the safe loading for any pattern of sharing, many tiers with one pair of enzymes, rings (PROOF 13). |
