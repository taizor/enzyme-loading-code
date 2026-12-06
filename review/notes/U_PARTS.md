# U_PARTS: (C1) for the U parts of the words rising at L - 2 (v2.21)

## Cone lemma (U-CONE-LEMMA)
For a U part v = (s_f, s_U) let F(v) = s_f - h(-s_U), h the support function of the U ratios at the cut (a maximum of
linear functions, so convex, positively homogeneous and subadditive). Then F(lambda v) = lambda F(v) for lambda >= 0 and
F(v + v') = s_f + s_f' - h(-s_U - s_U') >= s_f + s_f' - h(-s_U) - h(-s_U') = F(v) + F(v'). Hence v = sum lambda_i G_i + mu e_f
with lambda_i, mu >= 0 (constants, or polynomials nonnegative on the region) and F(G_i) >= 0 give F(v) >= 0. The support
function of dead words h_D (Proposition S92) is a maximum over a subset, so h_D <= h and (C1) for h implies it for h_D.

## Result (v2.21.3, verifiers/verify_uparts.py, 210 s)
Of the 35,505 distinct U parts of the class (rise generators x 37 single letters x last generators; the earlier count
35,506 was an off-by-one in the exploration tally), 35,457 satisfy (C1) by exact certificates and 48 are coupled:
- crude (31,163): s_f - X' (|s_1| + |s_2|) >= 0 on z >= beta_{L-1} (d_{L-1} >= (a + 1) S0 + 1 for both parities).
- pieces (4,294, all on the base domain, no splits needed): for each parity of T and each of the 8 pieces (sign of d_1, sign
  of d_2, which modulus is larger), F - bound - sum q_k g_k has nonnegative coefficients, q_k >= 0 rational,
  g_k = (constraint) x (one of 1, A, B, C, N0, S0, S1, w). Constraints: Q_{L-1}, Q_L (>= 0 for W >= W*, W* the largest root of
  the Theorem 25 forms), z - beta_k, w (z - beta_k), z (z - beta_k) for k = L - 2, 0, L (S113-WSTAR, S112-S113-LAST), and the
  piece constraints m_1, m_2, M - m >= 0. Bound on a piece: PREM-SIDED for mixed signs; for one sign
  h(d) <= (M - m) h(+-e_big) + m h(+-(1, 1)) (sublinearity) with h(+-e) <= X or X - 1 by side and h(+-(1, 1)) <= Pi - 1 (U-DIAG).
  The certificates (certificates/u_parts_cert.json.gz) come from an LP search (explore/v221/u_cert.py); the LP is only a search.
- coupled (48): explicit witnesses (path, rational W above every Theorem 25 root, exact F < 0 by the recursion of Lemma S64):
  (C1) is false for them; 45 fail on even-T paths and 3 only on odd-T paths. They go to P113_bad (K/P compensation).
  Two parts flagged in exploration step 7 were rounding artifacts (W rounded below W*); with W rounded up F > 0 (tight).

U-DIAG: h_t(+-(1, 1)) <= Pi_t - 1. Base: the nine points of H_0 have y_1 + y_2 in {0, 1}, so h_0(1, 1) = 1, h_0(-1, -1) = 0 <= n_0.
Step (Lemma S64 at u = (1, 1)): p' = max(n p + n + 1, (n + 1) q - n), q' = max(n q - n, (n + 1) p + n); with p, q <= Pi - 1 every
term is <= (n + 1) Pi - 1 when Pi >= 2 (u = (-1, -1) is the mirror).
U-REGION: S0 = sum over odd j <= T of n_j Pi_{j+1..T}, S1 = the same over even j in [1, T]; then X_T = Pi_T + S0,
Z_T = n_0 Pi_{1..T} + S1, Pi_{1..T} = 1 + S0 + S1, d_{t+1} = S0_t + [t even] (induction steps); beta_{L-1}, delta_{L-1},
beta_{L-2} from the rule, beta_0 and the last forms by the parity grouping; cross-checked on 200 explicit paths against
lib/domains.rule and lib/h1.Path.forms.

## U-COVERAGE
35,505 = 32,866 + 2,639: 32,866 parts arise from the 24 single letters that are generators of the letter cone (rise
generators x 24 x last generators is the construction of the paper, code/ksp_alltails2.py; same count), and 2,639 arise only
from the 13 other single letters (C0, C1, FC, X at 00/00, 01/01, 10/10, and uT). All 35,505 are treated, so the paper's set
is covered whichever construction is taken. The paper's 32,866 = 28,860 + 44 + 3,789 + 125 + 48 (crude, hull vertices, cone
placements, last parts, coupled); here every non-coupled part has its own certificate and the coupled set has 48 parts.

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
