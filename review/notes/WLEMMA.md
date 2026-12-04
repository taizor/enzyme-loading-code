# The threshold lemma (THRESHOLD-BOUND, v2.15)

Status: proved for every length and every size by `verifiers/verify_wlemma.py` (3 s), with the chart lemmas of
`verifiers/verify_charts.py` (notes/CHARTS.md); independently of code/. Not yet used: the non-exit test (row C157_d1)
needs a strengthened form (section 4).

## 1. Statement

Let 1 <= j <= L - 3, j < s <= L - 1, h the first largest tier among 0..j, and x = h if n_h >= n_s, x = s otherwise. With
Z = X_{L-1} - Q3 (X_{s-1} - 1), Q3 = prod_{s<k<=L-1}(n_k + 1), Z' = Z - [T even] and R = (n_L + 1) Z' + 2 (n_j + 1) X_{j-1}:

- n_L = 1, or 2 <= n_L <= n_x - 1: beta_x >= R;
- n_L >= n_x: max(beta_h, beta_s, beta_last) >= R, with beta_last = beta_L (T odd) or beta_main (T even).

Since W* + 1 > beta_i for the internal forms (premise S113-WSTAR), W* + 1 >= beta_L (T odd) and W* + 1 >= beta_main
(T even; verify_exit.py LASTEVEN), it follows that **W* + 1 >= R**. Equality R = beta_s holds for the sizes
(1, 1, 1, 2, 1, 1), j = 2, s = 3 and (1, 1, 2, 1, 1), j = 1, s = 2 (and W* + 1 > beta_s there, the root being larger).

## 2. Charts

- n_h = 1 (then h = 0 and every tier up to j is 1), n_h = 2, n_h >= 3.
- P = tiers 0..h-1 (sizes <= n_h - 1): empty, one tier (h = 1), at least two tiers (n_h = 2: ones, exact families; n_h >= 3:
  the bounded region). R2 = tiers h+1..j-1 (sizes <= n_h): empty, one tier, at least two (ones for n_h = 1, bounded region
  otherwise). n_j <= n_h (ends 1 and n_h). Middle j+1..s-1 and S2 = s+1..L-1: any sizes, nonempty ones with the START bounds
  (first - other >= 1; for an even length other >= 1, first >= 2); not both empty (j <= L - 3); S2 empty only if s = L - 1.
- All parities of h, j, s and L - 1; case H (n_s in [1, n_h]) and case S (n_s >= n_h + 1).
- T even, last form: (2 Pi_L - X_{L-1})/(n_{L-1} + 1) = G + 1 is at least 2 Pi_s (n_s + 1) - X_s when S2 is nonempty
  (n_{L-1} + 1 <= Q3, e3 < Q3, an integer) and equals 2 Pi_s - X_{s-1} when S2 is empty.

Every form and R are affine in the offsets of each segment and in n_j, n_s, n_L (checked on generic symbolic paths, AFFINE),
so on regions conv(vertices) + cone(rays) the vertices with the rays as free parameters are exact for nonnegativity.

## 3. Regions and counts

| region | test | charts |
|---|---|---|
| A: n_L = 1 | beta_x - R has nonnegative coefficients | 4,512 |
| B: 2 <= n_L <= n_x - 1 | the same at n_L = 2 and n_L = n_x - 1 (affine in n_L) | 3,168 |
| C: n_L = n_x + C | branch-and-bound on (n_s, C, segment parameters); leaves: one form with nonnegative coefficients, or lambda_a f_a + lambda_b f_b with nonnegative coefficients after cancelling one variable (lambda = the slopes, lambda_a + lambda_b with a positive constant term) | 4,512 |

Total 12,192 charts (verify_wlemma.py prints the counts and the number of leaves). Regression: the lemma on 3,000 random
paths with every (j, s); the Path formulas against domains.rule; the quotient bound of beta_main.

Negative tests (tests/test_wlemma.py): the START bounds removed, region B tested beyond n_x, a wrong coefficient in R: all
rejected. Class A (kept out): raising the bound of the tiers before h to 3 n_h does not break the charts of n_h >= 3.

## 4. What the non-exit test needs beyond the lemma

With W + 1 = R + w, the value of the four tight parts times W1 is at least
G(w) = (2(n_j + 1) X_{j-1} + w + Delta)(R + w) - 2(n_L + 1)(n_j + 1) X_{j-1} Z' - (2(n_L + 1)(P - 1) + n_L) D X_j,
with D = 1 + 2(n_j + 1) X_{j-1}/(R + w), Delta = (n_L + 1) eps Q3 (T odd) or 2 (n_L + 1) e3 (T even); G is increasing in w.
G(0) < 0 happens (21 % of the sampled cases), with a need below 4. The next step is the strengthened lemma
G(max(beta_h, beta_s, beta_last) - R) >= 0 on the same charts; it is not affine, so the bounded regions are taken with a
homogenized parameter (conv{V0, V1} = (V0 + u V1)/(1 + u)).
