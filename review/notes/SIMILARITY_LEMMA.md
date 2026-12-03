# Lemma S108 for every length, and the similarity families of P143 and P144 (v2.10, Priority B)

Status: proof by induction on the number of tiers; the induction step and the base are checked as symbolic identities in
free symbols by `verify_premises.py` (section S108). This replaces the finite check (2-4 tiers) of v2.9.

**Setting.** An alternating carrier word on tiers 1, ..., k (from the lowest, sizes n_1, ..., n_k) uses the carriers
A, B of Lemma S61 in turn: each acts on a KU or PU part as the similarity D(g, v) with g = -(n + 1) and offset
v = (0, -n) (A) or (-n, 0) (B). By Lemma S93, D(g_1, v_1) D(G, V) = D(g_1 G, V + G v_1) when the tier of (g_1, v_1) lies
below the word (G, V).

**Lemma.** Let P = prod (n_i + 1) and sigma = (-1)^k. The word has G = sigma P and V = sigma (p, -q) in the coordinate
order (offset coordinate of the lowest tier, the other coordinate), with integers p, q such that
(i) p + q = P - 1, (ii) p >= P n_1/(n_1 + 1) = n_1 prod_{i>=2}(n_i + 1), (iii) q >= 0, and for k >= 2
(iv) q >= P n_2/((n_1 + 1)(n_2 + 1)) = n_2 prod_{i>=3}(n_i + 1).

*Proof.* k = 1: G = -(n_1 + 1), V = -n_1 e_c with c the offset coordinate: p = n_1, q = 0; (i)-(iii) hold. Step: let the
word w on tiers 2..k satisfy the lemma with (P_w, p_w, q_w, sigma_w) and offset coordinate c_w of tier 2, and put tier 1
below it with the other carrier, offset coordinate c != c_w. Then G = -(n_1 + 1) sigma_w P_w = sigma P with
sigma = -sigma_w, P = (n_1 + 1) P_w, and V = V_w + G_w v_1: in coordinate c, -sigma_w q_w - sigma_w n_1 P_w =
sigma (q_w + n_1 P_w); in coordinate c_w, sigma_w p_w = -sigma p_w. So p = q_w + n_1 P_w and q = p_w: (i) p + q = P - 1;
(ii) p - n_1 P_w = q_w >= 0; (iii) q = p_w >= 0; (iv) q - n_2 prod_{i>=3}(n_i + 1) = p_w - P_w n_2/(n_2 + 1) >= 0 by
(ii) for w. QED

**Uses.**
* P143 (Proposition S121), word on tiers j + 2..L - 1 (k >= 2): the eight similarities (sigma = +-1, p at its two bounds
  plo = n_2 (n_3 + 1)(1 + M), phi = P - 1 - n_3 (1 + M), both coordinate orders) are the vertices of a set containing every
  actual similarity, and each tail entry is affine in (G, V) for fixed sizes (checked); so the eight cases imply all.
* P144 (Proposition S122): the word w on tiers j + 2..L - 1 lies above the C_0 letter of tier j + 1 in the whole word on
  tiers j + 1..L - 1. By the step above, e1 := p - n_{j+1} P'' = q_w and q := P - 1 - p = p_w, so w has
  G_w = -sigma P'', V_w = (-sigma q, sigma e1) in the order (c, c_w), with sigma the sign of the whole word
  (sigma = +1 iff j and T have the same parity, since the whole word has T - 2 - j tiers). For k_w >= 2, (iv) gives
  e1 >= 1 and (ii) gives e1 = P'' - 1 - p_w <= P''/(n_{j+2} + 1) - 1 <= P''/2 - 1; P'' >= 4. So
  (P'', e1) = (4 + 2E + F, 1 + E) with integers E, F >= 0, the family of `lib/c1.py`. Both coordinate orders are tested.
