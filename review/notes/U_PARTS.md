# U_PARTS: (C1) for the U parts of the words rising at L - 2 (v2.21, in progress)

## Cone lemma (U-CONE-LEMMA)
For a U part v = (s_f, s_U) let F(v) = s_f - h(-s_U), h the support function of the U ratios at the cut (a maximum of
linear functions, so convex, positively homogeneous and subadditive). Then F(lambda v) = lambda F(v) for lambda >= 0 and
F(v + v') = s_f + s_f' - h(-s_U - s_U') >= s_f + s_f' - h(-s_U) - h(-s_U') = F(v) + F(v'). Hence v = sum lambda_i G_i + mu e_f
with lambda_i, mu >= 0 (constants, or polynomials nonnegative on the region) and F(G_i) >= 0 give F(v) >= 0. The support
function of dead words h_D (Proposition S92) is a maximum over a subset, so h_D <= h and (C1) for h implies it for h_D.

## Status of the 35,506 distinct U parts (review/explore/v221)
Region: a = n_{L-2}, b = n_{L-1}, c = n_L, prefix n_0 = 1 + N0, Pi = 1 + S0 + S1, Pi' = (n_0 + 1) Pi, X' = (n_0 + 1) Pi + S0,
Z' = n_0 Pi + S1; W + 1 = lam beta_{L-1} + (1 - lam) beta_L + w with beta_{L-1} = b ((a + 1) Pi' (c + 2) + c d),
d = (a + 1) S0 + (1 | a), beta_L the last form of each parity. Bounds of h: the sided bounds (PREM-SIDED).
Passed: 35,082 (31,164 with the crude bound X' (|d_1| + |d_2|), 764 with the exact sided bounds, 2,794 with the beta_L
domains, 360 with splits of a, b, c). Open: 424 (8 are constant multiples in s_U of passed parts). Not yet a verifier; the
counts are exploration results and are not counted as certification.

## Comparison with the paper
Paper: 28,860 + 44 + 3,789 + 125 + 48 = 32,866 U parts; here 35,506 (generators of the letter cones; the difference of 2,640
is not yet classified).
