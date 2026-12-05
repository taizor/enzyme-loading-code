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

## v2.21 continued
- Constant-coefficient cones over the passed parts do not reach the 424 (explore 6).
- With the exact support function and W = W* on explicit even-T paths, 47 of the 424 have F < 0: (C1) is false for them,
  so they need the coupled argument with their K/P parts (P113_bad, Theorem S85 at the cut L - 3), not a sharper bound.
- S-procedure with Q_{L-1} and Q_L closes 10 more: 414 remain. The remaining non-coupled parts satisfy F >= 0 at W*
  numerically; a certificate needs the quadratic threshold (W* is a root, not a linear bound) in a form the coefficient
  test can use, e.g. z = beta + t with the root bound z (z - beta) >= beta - delta, or polynomial multipliers.
- Odd-T last form in the region (for the S-procedure): beta_L = (c + 1)(b + 1)((a + 1) Z' + a) + c (2 e + 1),
  e = (b + 1)(a + 1)(X' - Pi') + b, delta_L = (b + 1)((a + 1) Z' + a).

## Diagnosis (v2.21, explore 9-11)
The open non-coupled parts fail the coefficient test because the sided bounds of h are loose in same-sign directions (up to
3.6 times the exact value), on axis directions (2 times) and on the smaller side (1.5 times). A sharper lemma is needed:
sublinearity gives h(d) <= (M - m) h(+-e_big) + m h(+-(1, 1)) for same-sign d, and on samples h_t(e_i) = X, h_t(1, 1) = X - Z at
even t (mirror at odd t); the other diagonal value h_t(-1, -1) (even t) follows the recursion
q' = max(n q - n, (n + 1) p + n) and needs its own bound. With such a lemma 243 of the 369 parts would be candidates on the
base domain; 65 need the last form and 58 an earlier tier form.
