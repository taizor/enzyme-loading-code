# Modules

In logical order.

| file | lines | content |
|---|---|---|
| `Network` | 47 | **definitions**: mass-action network, Jacobian, e_r, stable sign, loading. |
| `SignReduction` | 207 | the sign follows from a trivial kernel (`stable_of_kernel`). |
| `Gen` | 372 | **definition of the networks** (`Arch`, `Safe`); the criterion, safe side (`propagate`, `safe_of`). |
| `SignFlip` | 201 | a zero of e_r gives a state with the wrong sign (`exists_negative`); separation. |
| `Eigen` | 70 | a wrong sign gives a positive real eigenvalue. |
| `GenUnsafe` | 400 | the criterion, unsafe side (`unsafe_of`); **`Exact`**, `exact_of`. |
| `Forest` | 205 | **Theorem 7**. |
| `GenPath` | 186 | **paths of tiers** (`path`); the criterion with functions on the natural numbers. |
| `PathTest` | 94 | symmetry and scaling of the test, the largest root of a quadratic, small parameters. |
| `TwoTiers` | 427 | the arithmetic of Theorems 18, 21, 24 and the unsafe tangent vectors. |
| `TwoThresholds` | 440 | **Theorems 18, 21, 24**. |
| `Path` | 160 | path products, weighted sums, the sequences Pi, d, c, the root W*(beta, delta). |
| `Threshold` | 53 | **definition of W*** of Theorem 25. |
| `FormsXY` | 300 | the forms of Theorem 25 with the coefficients X, Y; `forms_of_ge`. |
| `Envelope` | 220 | the envelope of the tiers (PROOF 5.2). |
| `ShortCore` | 473 | the chain and the final cases (PROOF 5.3, 5.4). |
| `SafeSide` | 218 | the safe side of Theorem 25 (PROOF 5.1); **`netKP`**. |
| `SharpChain` | 197 | the amplification along the path (PROOF 5.5). |
| `Sharp` | 348 | **Theorem 25**. |
| `OneTier` | 99 | **Theorem 5**; states exist (`exists_state`); a path with own enzymes is a forest (`cascade_own`). |
| `Core` | 13 | imports the theorems. |
