# CHECKPOINT (v2.13: H1 = Proposition S59 and T173 for every length; premises S64, SIDED, S112W; S151 map)

Baseline v2.12 = bbc956f, zip 1902a685..., manifest 3,193 entries: verified (Gate 0). Ledger baseline 27/10/78/1.

| item | state | where |
|---|---|---|
| H1: S59 (row P81) | proved for every T >= 4: forms on symbolic layouts (blocks with Fact 2), 25 layouts, 408 comparisons, roots positive, coverage of every (T, i) | lib/h1.py, verifiers/verify_h1.py, notes/H1_S59.md |
| H1: short paths (row T173) | 3 -> 2 -> 1 tiers for every size; 17 closed one-tier letters positive | verify_h1.py SHORT |
| S112/S113 lower bounds of W* | W* + 1 >= beta_L >= n_L X (odd T), >= n_L X and >= beta - 1 (even T), every length | verify_h1.py S112W |
| S64 | proved for every t and n (base t = 1 from the nine points of H_0, step from v2.12) | notes/S64_STEP.md, verify_premises.py S64 |
| sided bounds (P144-P146 (C1)) | proved for every t from S64 (104 ray inequalities) | notes/SIDED_BOUNDS.md, verify_premises.py SIDED |
| S99 / C157_d2 | c_kp >= x_8 = W - n_L + 1 on every last column (the exit weight r_0 >= x_8 with rho_bar >= 1) | verify_premises.py S99 |
| premises | normalized to premise ids (review/PREMISE_IDS.tsv); open: S78-S109, S99-GENERATORS, Lemma S99 (d) formula, the forms' attainment (Theorem S53) | review/ledger.py CANON |
| Bj exceptions | same case ids for P145, P146a, P146b_top in every class; (odd, odd) within (even, even) | notes/BJ_EXCEPTIONS.md |
| S151 map | review/S151_MAP.tsv (review/s151_map.py) | notes/S151_MAP.md |
| C157_d2, C157_d1, S134, S135 | not started as computations (scope in notes/S151_MAP.md) | next version |

Restart: `python3 review/verify.py --certificates --mode incremental`, `python3 review/ledger.py`, `python3 review/s151_map.py`,
tests test_h1, test_premises, test_ledger, test_runner.
