# Benchmarks of the module certificates (Phase B, B6)

Machine: x86_64, 2 cores, Python 3.13.18. Produced by `bench_modules.py` (data: `BENCHMARKS.json`).

A: `code/exact_suite.py` (rates expanded in flux rays, every flux pattern): wall seconds of the original run (logs) and CPU seconds / peak memory measured here for some modes (convdual/none was not rerun: 44 min in the original log).
B: the k x k kernel determinant in (v, alpha) after the loading substitution. C: every coefficient at every vertex.

| mode | A log s | A monomials | A CPU s here | A peak MB | k | parameters | vertices | coefficients | B CPU s | C CPU s | C evaluations |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1site/none | 0 | 480 |  |  | 3 | 3 | 8 | 16 | 0.1 | 0.0 | 320 |
| 1site/K | 0 | 240 |  |  | 2 | 3 | 8 | 8 | 0.01 | 0.0 | 112 |
| 2site/none | 0 | 50580 | 2.0 | 138.8 | 3 | 6 | 64 | 57 | 0.3 | 0.01 | 11584 |
| 2site/K | 0 | 17820 |  |  | 2 | 6 | 64 | 20 | 0.05 | 0.0 | 2752 |
| 3site/none | 61 | 3664872 | 57.1 | 543.4 | 3 | 9 | 512 | 136 | 0.95 | 0.11 | 260096 |
| 3site/K | 13 | 997380 | 13.2 | 232.0 | 2 | 9 | 512 | 37 | 0.07 | 0.03 | 47104 |
| conv1/none | 0 | 23040 | 1.4 | 133.8 | 4 | 5 | 48 | 40 | 0.62 | 0.0 | 8064 |
| conv1/Ka | 0 | 11520 | 1.4 | 132.6 | 3 | 5 | 48 | 20 | 0.1 | 0.0 | 3360 |
| conv1/Kb | 0 | 11520 |  |  | 3 | 5 | 48 | 20 | 0.09 | 0.0 | 3360 |
| conv1/KaKb | 0 | 5760 | 1.3 | 131.7 | 2 | 5 | 48 | 10 | 0.02 | 0.0 | 1344 |
| prime/none | 0 | 71676 | 2.6 | 143.6 | 4 | 6 | 64 | 80 | 0.94 | 0.01 | 25728 |
| prime/Ka | 0 | 35748 |  |  | 3 | 6 | 64 | 40 | 0.16 | 0.0 | 8960 |
| prime/Kb | 0 | 35748 |  |  | 3 | 6 | 64 | 40 | 0.13 | 0.0 | 8128 |
| prime/KaKb | 0 | 17820 |  |  | 2 | 6 | 64 | 20 | 0.04 | 0.0 | 2752 |
| convdual/none | 2666 | 71093646 |  |  | 4 | 10 | 2304 | 216 | 8.34 | 1.91 | 4308480 |
| convdual/Ka | 384 | 24708924 | 330.6 | 686.1 | 3 | 10 | 2304 | 75 | 0.5 | 0.45 | 997632 |
| convdual/Kb |  |  |  |  | 3 | 10 | 2304 | 75 | 0.47 | 0.43 | 997632 |
| convdual/KaKb | 111 | 8584866 | 78.2 | 315.0 | 2 | 10 | 2304 | 26 | 0.07 | 0.1 | 221184 |

Totals over the modes in the logs: A 3235 s (original run, wall seconds; checks.tsv estimates the row T5_conv at 600 min), B + C 16 s.
Largest intermediate object: A 71,093,646 monomials (convdual/none); B/C 216 coefficients, each a multi-affine polynomial in 10 parameters, evaluated at 2,304 vertices.
Certificate: `review/certificates/modules.json`, 166 KB for all 18 modes. Verification: `verify_modules.py` about 220 s (most of it the symbolic check of the kernel with sympy); the second implementation in `lib/compose.py` (python-flint) checks the kernel and kappa of convdual in 1.4 s.
Symmetry: Ka <-> Kb is an automorphism of conv1 and convdual (checked: mode Kb is the image of mode Ka; modes none and KaKb are invariant), so one of the two one-input modes could be skipped; at these costs the saving is immaterial and every mode is certified. prime has no such symmetry.
Composed networks (verify_composition.py): the identities of Lemmas 8-10 and direct certificates of five networks of up to 18 species in about 80 s.
