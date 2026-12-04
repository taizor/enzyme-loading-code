# Benchmarks v2.13 (H1 for every length; S64, sided bounds, W* bounds; S151 map)

| metric | v2.12 | v2.13 |
|---|---|---|
| independently verified proof obligations (of 116) | 27 | 29 (P81 = Proposition S59, T173 = short paths) |
| ledger: independent / rerun verified / rerun output only / original log only | 27 / 10 / 78 / 1 | 29 / 10 / 76 / 1 |
| verifiers | 21 | 22 (verify_h1) |
| premise ids still hand proofs (P143-P146) | sided bounds, S78-S109, S99 generators, S112-S113, theta | S78-S109, S99 generators, Lemma S99 (d) formula, Theorem S53 attainment |

## H1 (Proposition S59, T173)

| | archive | v2.13 |
|---|---|---|
| claim | identities (A)-(E) checked symbolically for T = 4..11 (ksp_mono_AB.py), numerically to T = 10 | every T >= 4 |
| method | per-T expansion | 25 symbolic layouts (explicit ends, blocks of >= 2 tiers with Fact 2), 408 comparisons |
| identities | hand-derived closed forms (A)-(E) | not needed: the forms are evaluated on the layouts from their definitions, and the differences are checked coefficientwise |
| roots | stated | 2 beta - delta - 2 >= 0 for every form (positive largest root) |
| coverage | - | every (T, i) by one layout (argument; checked mechanically for T <= 40) |
| time | 1 min (T <= 11) | about 13 min |
| short paths (T173) | ksp_short_mono.py | 3 -> 2 -> 1 and 17 closed letters, from the letter database |

## Premises closed for every size

| premise | v2.13 |
|---|---|
| Lemma S64 | base t = 1 added (8 cones from the nine points of H_0): proved for every t, n |
| sided bounds of h_t (used by every (C1) test of P144-P146) | proved from S64 (104 ray inequalities) |
| Lemma S112 / Proposition S113 lower bounds of W* | proved on the layouts for every length |
| c_kp >= x_8 = W - n_L + 1 (exit weight of Proposition S134) | checked on every last column |

## Priority D

The new checks found one more identity gap (class C): the S64 base used the point p* = (n0 + 1, -n0) without checking that
it is in H_0; removing it from H_0 was not rejected; now bound (`ps in H0`). Negative tests: tests/test_h1.py (11),
tests/test_premises.py (+4).

## Priority 7

The Bj exception sets of P145, P146a and P146b_top are equal as sets of case ids in every class (notes/BJ_EXCEPTIONS.md).
