# RISE2: words rising at L - 2 (Propositions S89-S92), v2.20

Verifier `verifiers/verify_rise2.py` (about 2 min; letters of research/TIER_LETTER_DATABASE.json and the generator
cones), negative tests `tests/test_rise2.py` (8). Notation: a = n_{L-2}, b = n_{L-1}, c = n_L, z = W + 1, Pi' = pr(0, L-3),
kappa = b (c + 2), beta_t(x, z) = X_t x + Z_t z with beta_t = (n_t + 1) beta_{t-1} + n_t c_t (c_t = x odd t, z even t).

## Lemma S89 (bounds), every T
The rule form at i = L - 1 is beta_{L-1} = b (Pi_{L-1} (c + 2) + d_{L-1} c) (M_{L-1} = 1, P_L = c + 1), with
Pi_{L-1} = (a + 1) Pi', d_{L-1} = E_1(0, L-2) + [L-1 odd] >= 1 (tier 1 <= L - 2) and Pi' >= 2. W* + 1 > beta_{L-1}
(S113-WSTAR) gives z >= kappa (a + 1) Pi' + b c, so Pi' <= (z - b c)/(kappa (a + 1)) and z >= 2 kappa (a + 1) + b c >= 6 Pi'.
(The paper derives z >= kappa (a + 1) Pi' + abc or + bc from Q_{L-1}; the rule form gives the bound for both parities.)

## Support function at the cut (Lemma S68 claim)
From Lemma S64 (exact recursion, verify_premises.py S64) at u_0 = (x, -z), x > z > 0: p_t = max(n p + (n+1) x, (n+1) q + n z),
q_t = max(n q + (n+1) z, (n+1) p + n x). With p_0 = (n_0+1) x + n_0 z, q_0 = n_0 x + (n_0+1) z (the first letters), the claim
p_t = beta_t and p_t - q_t >= x - z at even t, q_t = beta_t and q_t - p_t >= x - z at odd t, holds for every t (induction
step checked symbolically; beta_t >= beta_0 >= 2x). H_t is symmetric under the exchange of the two U coordinates (first
letters and middle-letter offsets are closed under it), so h_t(-x~, z~) = h_t(z~, -x~).

## Proposition S90, every even T
The canonical tail is V = (rise mid-037)(C0:10/01 on tier L - 1, level 2)(last-254), computed from the database: s_f = rho,
s_U = (a + 1)(x~, -z~) with x~ = W - c + 1, z~ = c ((b + 1) W + 2 b + 1) (z~ >= x~ >= 0 for W >= c - 1), zero P row and the K
row of the statement. L - 3 is even, so h_{L-3}(-s_U) = (a + 1) beta_{L-3}(z~, x~) = (a + 1)(X' z~ + Z' x~). The main last form
of Theorem 25 for even T (beta_L = G h + n_L (2 e' + n_{L-1} + 2), delta_L = (2 n_L + 1) G + 2 n_L f' (n_{L-2} + 1)) with the
parity sums G = Z, e' = (b + 1)(X - Pi), f' (a + 1) = 1 + X - Pi and X = (a + 1) X' + a, Z = (a + 1) Z', X + Z + 1 = 2 Pi gives
beta_L = c (b + 1) X + Z + c, beta_L - delta_L = Z c (b - 1) + 2 b c (X - Pi) + b c, and
s_f - (a + 1) beta_{L-3}(z~, x~) = rho - alpha X' - gamma Z' = Q_L(W), alpha = (a + 1) z~, gamma = (a + 1) x~: identities in
X', Z' (every length). Q_L(W) >= 0 for W >= W*.

## Proposition S91, (C2) and (C3)
Every tail of the class is (rise generator)(single letter at level 2)(last generator) up to nonnegative combinations: 85,440
products, 57,188 distinct tails, 46,420 distinct K and P rows (the P rows by the mirror (p, Q_2, Q_1)). The K box of Lemma S78
holds for W + 1 >= 6 Pi' (KBOX6) and gamma, theta increase with Pi', so Pi' <= (z - b c)/(kappa (a + 1)) gives the test
s_K1 D' E - |s_c| kappa (a + 1) E - |s_K2| (kappa^2 (a + 1)^2 W^3 - D' E) >= 0 with D' = kappa (a + 1)(W + 2) - 2 (z - b c),
E = kappa (a + 1) W^2 - 6 (z - b c) + 6 kappa (a + 1); |s| is bounded by its absolute-coefficient polynomial; coefficients in
a = 1 + A, b = 1 + B, c = 1 + C, z = 2 kappa (a + 1) + b c + w. Every row passes without splits. On the base domain
z >= 2 kappa (a + 1) with Pi' <= z/(kappa (a + 1)) 48 rows fail; the term b c of the rule form closes them.
This replaces P113_kp (24 rows) and covers the 21,454 rows of the paper.

## Open (v2.20)
(C1) for the U parts (P113_cert: 44 hull vertices and 3,789 U parts in their cones; P113_open: 125; P113_bad: 48 coupled tails)
and Proposition S92 (P114_cone, P114_sym). P113_vert is diagnostic (checks.tsv), classified as such in the ledger.
