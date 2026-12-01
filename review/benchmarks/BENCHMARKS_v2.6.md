# Benchmarks v2.6: shared-enzyme motifs (Proposition 11, Corollary 26, Proposition 16)

Machine: x86_64, 2 cores, Python 3.13.18. Data: `BENCHMARKS_v2.6.json` (`bench_shared.py`); modules of Theorem 7: `BENCHMARKS.md` (v2.5).

Units differ and are not mixed: **old** = wall seconds summed from the stored logs of the original programs (other machine and day; for P9 the release check of 27 November); **new** = CPU seconds measured here. The checks.tsv estimates (P9 18 min, C174_clamped 120 min, P15_W7 600 min) are a third kind of number and are only quoted.

| case | old: monomials (flux rays, all patterns) | old: log wall s | new: k | coefficients | parameter terms | vertex points | kappa check CPU s | determinant CPU s | vertex test CPU s | peak MB (process so far) |
|---|---|---|---|---|---|---|---|---|---|---|
| parallelP/none | 172,800 | 4 | 5 | 192 | 1,584 | 64 | 0.05 | 0.05 | 0.0 | 85.4 |
| sibP/none | 30,961,440 | 1,070 | 6 | 1148 | 14,251 | 512 | 0.71 | 1.4 | 0.09 | 373.8 |
| sharedPdd/none | — | — | 4 | 824 | 7,992 | 4,096 | 39.6 | 0.24 | 0.42 | 881.4 |
| sharedPdd/E1 | 231,657,084 | 5,686 | 3 | 286 | 1,484 | 4,096 | 25.34 | 0.02 | 0.06 | 881.4 |
| sharedP31/none | 615,599,028 | 30,839 | 4 | 760 | 6,414 | 65,536 | 24.74 | 0.18 | 5.17 | 2018.4 |

Notes.
* sharedPdd/none has no old row: its safe side is Theorem 18 (verify_theorem18.py); it is certified here as a cross-check.
* The kappa check is the exact instance of the General Kernel Reduction Lemma for each network; the lemma itself is proved in `review/notes/GENERAL_KERNEL_LEMMA.md`, so this time is a safeguard, not part of the reduction. Without it, every case takes under 6 s of CPU.
* sibP: 30,961,440 monomials in flux rays (1,070 s of wall time in the stored log) against 1,148 concentration coefficients (14,251 parameter terms) at 512 vertex points, about 1.5 s of CPU.
* sharedP31: 615,599,028 monomials (30,839 s of wall time over the two stored halves) against 760 coefficients at 65,536 box-vertex points over the 16 direction patterns, about 5.4 s of CPU (W kept symbolic; exact signs in Z and Q(sqrt 19)).
* Full independent verification (`verify_shared.py`, all five cases, controls and the scope counterexample): about 160 s of wall time.
