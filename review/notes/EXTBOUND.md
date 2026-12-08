# The threshold bound of the extended path (v2.27, EXT-BOUND)

Paths. Open-start path (n_0, ..., n_L), tiers 0..L, chain X_0 = n_0 + 1, Z_0 = n_0, X_t = (n_t + 1) X_{t-1} + n_t [t odd],
Z_t = (n_t + 1) Z_{t-1} + n_t [t even], Pi_t = pr(0, t), X_t + Z_t = 2 Pi_t - 1. Extended closed path (n', n_0, ..., n_L) with
L' = L + 1; its chain X'_t starts at X'_0 = n' + 1; at n' = 1, X'_{t+1} = X_t + 2 Z_t + 1 (verify_s141.py WBOUND).
W* = W*(n', n_0, ..., n_L) is the largest root over the forms of the extended path; z = W + 1.

Claim (proved). For every n' >= 1 and L' >= 3: W* + 1 >= beta_L >= n_L X'_{L'-1}(1) + 2, hence for W >= W*:
W >= n_L X'_{L'-1}(1) + 1 = n_L (X_{L-1} + 2 Z_{L-1} + 1) + 1 >= X_t + 2 Z_t + 2 for every t <= L - 1.

Proof. On the region of lib/uparts.py for the extended path (first-tier variable N0 = n' - 1, all later tiers free), the
polynomial beta_L - n_L X'_{L'-1} - 2 has nonnegative coefficients in both parities (minimum 1 for even T, 4 for odd T, at the
all-ones path), and X'_{L'-1} has nonnegative coefficients, so it is nondecreasing in n'. With z - beta_L >= 0 (S112-S113-LAST;
a generator of the region, the premise of U-REGION): z - n_L X'(1) - 2 = (z - beta_L) + (beta_L - n_L X' - 2) + n_L (X' - X'(1)).

Boundary. n' = 1 and n_L = 1 are N0 = 0 and C = 0 in the region; the shortest case L' = 3 is S0 = S1 = 0; the all-ones path gives
slack 1 / 4; there is no equality for L' >= 3. The closed path (1, 1, 3) (L' = 2, outside the claim) attains beta_L = n_L X + 2
exactly (regression in verify_extbound.py). Numerically, 900 extended paths (n' = 1, 2, 5) satisfy the claim with W* (cross-check
only). Proposition S144 needs L' >= 4 (open T >= 4), inside the claim.
