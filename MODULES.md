# Modules

In logical order.

| file | lines | content |
|---|---|---|
| `Statement` | 389 | **all definitions and all statements**; the only file that has to be read to know what is proved. |
| `SignReduction` | 212 | the sign follows from a trivial kernel (`stable_of_kernel`). |
| `Gen` | 331 | the criterion, safe side (`propagate`, `safe_of`). |
| `SignFlip` | 202 | a zero of e_r gives a state with the wrong sign (`exists_negative`); separation. |
| `Eigen` | 72 | a wrong sign gives a positive real eigenvalue. |
| `GenUnsafe` | 396 | the criterion, unsafe side (`unsafe_of`), `exact_of`. |
| `Forest` | 192 | **Theorem 7**. |
| `GenPath` | 172 | the criterion on paths, with functions on the natural numbers. |
| `PathTest` | 93 | symmetry and scaling of the test, the largest root of a quadratic, small parameters. |
| `TwoTiers` | 262 | lemmas on one tier (`Sr`, `tier0`, `small_a`); the arithmetic and the unsafe tangent vectors of Theorem 24. |
| `TwoThresholds` | 248 | **Theorem 24**; the rules `Sr`, `Er`; normalization. |
| `Shared` | 738 | **what Theorems 18 to 23 have in common**: the numbers of the test, removing tiers, `Reach`, extending values to all tiers (PROOF 6, 7.1, 7.3). |
| `OnePSafe` | 549 | the safe side of Theorem 20 (PROOF 6). |
| `OneP` | 259 | **Theorems 19, 20**; the unsafe side; the words of the paper. |
| `AllKSafe` | 494 | the safe side of Theorem 23 (PROOF 6). |
| `AllK` | 296 | **Theorem 23**. |
| `TwoKSafe` | 404 | the safe side of Theorem 22 on the span (PROOF 7.2). |
| `TwoK` | 288 | **Theorem 22**. |
| `Corollaries` | 59 | **Theorems 18, 21**. |
| `Path` | 146 | path products, weighted sums, the sequences Pi, d, c, the root W*(beta, delta). |
| `FormsXY` | 300 | the forms of Theorem 25 with the coefficients X, Y; `forms_of_ge`. |
| `Envelope` | 220 | the envelope of the tiers (PROOF 5.2). |
| `ShortCore` | 473 | the chain and the final cases (PROOF 5.3, 5.4). |
| `SafeSide` | 212 | the safe side of Theorem 25 (PROOF 5.1). |
| `SharpChain` | 197 | the amplification along the path (PROOF 5.5). |
| `Sharp` | 341 | **Theorem 25**. |
| `OneTier` | 99 | **Theorem 5**; states exist (`exists_state`); a path with own enzymes is a forest (`cascade_own`). |
| `Core` | 12 | **`EL.main`**: all statements are proved. |
