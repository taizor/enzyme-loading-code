# Chart lemmas (v2.15, in progress)

Status: `verifiers/verify_charts.py` (under a second), independently of code/. These are the building blocks of the charts
of rows C157_charts and C157_d1 (the archived charts Co/Ce, So/Se, Ev/Eo/Ov/Oo of ksp_transG.py); the chart inclusions of
those rows are not yet closed.

1. **Segments of bounded tiers.** For a run of at least two consecutive tiers, all of size at most m, with odd and even X
   offsets (e, g) (X after = (1 + e + g) X before + e), ending on an odd tier:
   e >= 1, g >= 2, (2m + 1) g - e >= 1, 2m e - g >= 0; ending on an even tier, the same with e and g exchanged. The region is
   conv{(1, 2), (1, 2m), (4m + 1, 2)} + cone{(2m + 1, 1), (1, 2m)} (for the odd ending, in (e, g)). Proof: the bases of two
   and three tiers, and the step that appends a pair of tiers of the two parities; every quantity is multilinear in the two
   new sizes, so the sizes 1 and m suffice, and each conclusion is a nonnegative combination of the four invariants
   (56 cases). Exhaustive regression for sizes <= 4 and lengths <= 7. The bounds are sharp (attained).
2. **Segments of ones.** (e, g) = (2v, v) or (v, 2v + 1) ending even, (v, 2v) or (2v + 1, v) ending odd (even or odd length).
3. **Prefix.** c_i = Pi_i - d_i satisfies c_{i+1} = (n_i + 1) c_i + [i odd] - [i + 1 odd], c_0 = 1, and D_j = 2 c_j - Pi_j
   (= c_j - d_j) is n_0 - 1 >= 0 for j = 1 and at least 2 for j >= 2; for prefixes of ones 3 c_j = 2 Pi_j + (-1)^j.

Use in the threshold lemma (notes/C157_D2.md section 6 and section 7): every quantity of the candidate lemma
W* + 1 >= (n_L + 1) Z' + 2 (n_j + 1) X_{j-1} (the rule forms and the right side) is affine in the offsets of each segment and
in each of the sizes n_j, n_s, n_L; on a region conv(V) + cone(D) an affine function is nonnegative iff it is at the vertices
and nondecreasing along the directions. This removes the [0, 1] variables of the archived charts.
