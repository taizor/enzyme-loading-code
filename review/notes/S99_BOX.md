# Lemma S99, item 1 (the KP box) for every length (v2.12, Priority C)

Status: analytic proof by induction over the tiers; the base and the step are finite symbolic checks against the letter
database (`verify_premises.py`, section S99). Items 2 and 3 of the lemma are the block structure of Lemma S62 (checked
for every letter in `verify_core_d23.py` SETUP). The list of generators (a)-(d) that follows from items 1-3 remains a hand
proof of the paper.

**Claim.** At every cut t (the suffix word on tiers t + 1, ..., L - 1 followed by a last column), the KP part of a level-2
right vector is zero unless the suffix word is all C0, and then it equals rho (zeta, 1) with rho >= rho_bar_t c_kp > 0 and
|zeta|_inf <= theta_t, where theta_{L-1} = (n_L + 1)/(W - n_L + 1), theta_{t-1} = (theta_t + n_t)/(W - n_t + 1) and
rho_bar_t = prod_{t < i < L}(W - n_i + 1), for W >= max n_i.

*Proof.* Base (cut L - 1, empty word): the KP part of a last column is (k1, k2, k0) with k0 = c_kp. For each of the 16
last columns with a nonzero KP part, k0 is a polynomial in n_L - 1 and W - n_L with nonnegative coefficients and not zero,
each k_i has a fixed sign, and (n_L + 1) k0 - |k_i| (W - n_L + 1) has nonnegative coefficients in the same variables; so
rho = k0 = c_kp and |zeta_i| = |k_i|/k0 <= theta_{L-1}.

Step (a letter of size n on tier t): a non-C0 letter (X, C1, FC and uT) has a zero KP -> KP block, so the KP part vanishes;
a C0 letter has the block [[-1, 0, -b], [0, -1, a], [0, 0, W - g]] (Lemma S62), so rho (zeta, 1) becomes rho' (zeta', 1)
with rho' = (W - g) rho and zeta' = (-zeta_1 - b, -zeta_2 + a)/(W - g). For each of the 9 C0 letters, |a| <= n, |b| <= n and
g <= n - 1 for every n >= 1 (checked), so W - g >= W - n + 1 >= 1, rho' >= (W - n + 1) rho and
|zeta'|_inf <= (theta_t + n)/(W - n + 1) = theta_{t-1}. QED

**Uses.** The exact box values of Proposition S123 (theta_{L-1}) and of Proposition S124 (b) (theta_{j+1} =
(theta_{L-1} + n_{L-1})/(W - n_{L-1} + 1), rho_bar_{j+1} = W - n_{L-1} + 1): the generators of kind (d) take zeta at the
corners (+-theta, +-theta) of the box and rho = R1 c_kp with R1 >= rho_bar; a test affine in zeta holds on the box iff it
holds at the corners, and a test affine in R1 holds for every R1 >= rho_bar iff its R1 coefficient and its value at
rho_bar are nonnegative (lib/short.py).
