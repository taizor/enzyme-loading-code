# Benchmarks v2.7 (Phase C1)

Units are kept apart: CPU or wall seconds measured here (one core of a 2-core Linux machine) and estimates from
checks.tsv are different kinds of numbers.

| item | old (original programs) | new (v2.7) |
|---|---|---|
| P144_dom: domain conditions Bj1x, BL1x | 600 random sizes per domain (checks.tsv: 1 min); a finite check | a proof for all sizes; the verifier checks every step symbolically, 57 polynomial identities (T = 4..9) and 1,800 random sizes in about 1 s |
| C174_unsafe: leading coefficient (W - 7)/2 | tropical leading term of e_r along the family (`code/mapk_lead.py`, `tropdet.py`) | kernel determinant F (54,110 terms, 10 s) and the family substituted exactly in Q[s, W] (about 30 s) |
| Corollary 26 composition | stated in the text (Theorem 12) | hypotheses checked and the Lemma 8 identity of the 21-species cascade verified exactly (10 s) |
| Root polytope vertices | - | P_2..P_5 and 114 sign-restricted polytopes by exact enumeration, about 7 s |

## The tier transfer of Theorem 25 (C2)

| | states | method | time |
|---|---|---|---|
| A. existing tier letters (`code/ksp_tletters.py`) | 20 | needs the pickles of the build steps; not run here | - |
| B. direct kernel determinant (`direct_F`) | - | fraction-free elimination in all variables | T = 3 symbolic: a few s; T = 4 symbolic: exceeds the memory of this machine; T = 4..6 at a point: up to about 7 s |
| C. exterior transfer (`transfer_F`) | 20 (all reachable for the sizes checked) | tier operators on sum_j Lambda^j A (x) Lambda^j B | T = 3 symbolic: about 3 s; T = 4..6 at a point: 0.1-0.4 s |

Largest objects: the symbolic determinant of the (1,1,1) network with the loading substitution has 39,490 terms; the
MAPK cascade determinant 54,110 terms. Peak memory stayed below 6 GB (the runs are limited with ulimit).
The vertex letters (79/728/271) and generator cones (33/282/77) of Lemma S55 have not been rebuilt yet, so no comparison
of letter or generator counts is possible in this version.
