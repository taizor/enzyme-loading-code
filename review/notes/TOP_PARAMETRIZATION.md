# The top-tier parametrization of Proposition S123 for every length (v2.11, row P145_par)

Status: analytic proof. The algebraic steps are checked as symbolic identities and the result is checked by regression at
actual sizes in `verify_premises.py` (section TOP). This replaces the check at 8,000 random similarities of the v2.6 archive
(`ksp_t1b_parcheck.py`).

**Setting.** Proposition S123: 1 <= j <= L - 5. The letter on tier L - 1 (size m = n_{L-1}) has g = +-n; below it, the
alternating word S1 on tiers j + 1, ..., L - 2 has k1 = L - 2 - j >= 3 tiers. The whole alternating word on tiers
j + 1, ..., L - 1 (used by the regions, not by the tails) has k1 + 1 tiers.

## 1. The similarity of S1 (the tails)

By Lemma S108 (every length, `notes/SIMILARITY_LEMMA.md`), S1 acts as D(G1, V1) with G1 = sigma1 P1,
V1 = sigma1 (p1, -q1) in the order (offset coordinate of tier j + 1, other coordinate), sigma1 = (-1)^{k1}, P1 = prod
(n_t + 1) over its tiers, p1 + q1 = P1 - 1. Split off its lowest tier j + 1 (size n1 = n_{j+1}): the word w on tiers
j + 2, ..., L - 2 has k1 - 1 >= 2 tiers, and the induction step of Lemma S108 gives p1 = n1 P1'' + q_w, q1 = p_w with
P1'' = P_w. Put e1 = q_w. Then, exactly as in Proposition S122 (`notes/SIMILARITY_LEMMA.md`, "Uses"):

* (iv) for w (k1 - 1 >= 2) gives e1 >= 1;
* (ii) for w gives e1 = P1'' - 1 - p_w <= P1''/(n_{j+2} + 1) - 1 <= P1''/2 - 1;
* P1'' >= 4 (at least two factors, each >= 2).

So (P1'', e1) = (4 + 2E + F, 1 + E) with integers E = e1 - 1 >= 0 and F = P1'' - 2 e1 - 2 >= 0 (e1 <= P1''/2 - 1 iff F >= 0),
and every size vector with k1 >= 3 is covered. sigma1 = (-1)^{L-2-j} = (-1)^{T-3-j} = -sg with sg = +1 iff j and T have
the same parity. The tails are tested with both coordinate orders, (-sg P1, -sg p1, sg q1) and (-sg P1, sg q1, -sg p1)
(`lib/c1.RegionTop.sims`). Only the similarity of S1 enters the tails (the letter of tier L - 1 is part of the generator).

## 2. The whole word (the regions)

Claim: P = (m + 1) P1 and p = (m + 1) p1 + [L - 1 - j odd] m, with p the alternating sum
p = sum_{k odd} n_{j+k} prod_{t = j+k+1}^{L-1} (n_t + 1) that the region formulas use (`notes/DOMAIN_LEMMA.md`).

*Proof.* P: one more factor (m + 1). p: for j + k <= L - 2 the product over t = j + k + 1, ..., L - 1 is (m + 1) times the
product over t <= L - 2, so these terms give (m + 1) p1^alt with p1^alt the alternating sum of S1; the remaining term
k = L - 1 - j (present iff it is odd) is n_{L-1} * (empty product) = m. Finally p1^alt = p1, the similarity value of
Lemma S108: both satisfy p = n_1 P_w + (P_w - 1 - p_w) with p = n_1 for one tier. For the alternating sum this is
P_w - 1 = sum_{i >= 2} n_i prod_{t > i}(n_t + 1) (telescoping), whose odd-position part is P_w - 1 - p_w. QED

## 3. What is checked by machine

`verify_premises.py`, section TOP:
* symbolic: the telescoping step, the split of q = P - 1 - p in both parities of L - 1 - j, and e1 <= P1''/2 - 1 iff F >= 0;
* regression (not part of the proof): random size vectors with T = 7..12 and every 1 <= j <= L - 5 (525 cases). The region
  variables of the sizes are integers >= 0, S1 composed letter by letter (Lemma S93) has one of the two similarities of
  its class, the whole word has the stated (P, p), and the regions of `lib/c1.RegionTop` at w = 0 equal beta_j (Bj),
  beta_{L-1} (BL1x) and beta_L (K3, odd T), and are at most beta - 1 (K3, even T).

## 4. The prefix relaxation used by RegionTop (new in v2.11; a containment proof)

All quantities of the (C1) test depend on the prefix (tiers 0, ..., j - 1) only through X' = X_{j-1} = (n_0 + 1) Pi + S_0
and Z' = Z_{j-1} = n_0 Pi + S_1, Pi = 1 + S_0 + S_1 (`notes/DOMAIN_LEMMA.md` step 2): the sided bounds use X', Z'; the
regions Bj, K3 use X', Z'; BL1x uses 2 (n_0 + 1) Pi = X' + Z' + 1. Put Zt = Z' - 1 and D = X' - Z' - 1. On the original
region Zt = n_0 Pi + S_1 - 1 >= 0 and D = Pi + S_0 - S_1 - 1 = 2 S_0 >= 0. So the original region (variables N0, S0, S1 >= 0)
is mapped into the relaxed region (Zt, D >= 0, all other variables unchanged), and a test that has nonnegative
coefficients in (A, N1, E, F, Mt, C, Zt, D, w) holds at every point of the original region. The relaxed region forgets
that D is even and that Z' is at least n_0 Pi; nothing else. This halves the number of terms of the regions (288 -> 144)
and makes the (C1) run about five times faster, with the same outcome per case in the pilot.

## 5. theta_{L-1}

theta_{L-1} = (n_L + 1)/(W - n_L + 1) is exact (Proposition S123), so a test linear in theta_{L-1},
e = e0 + e1 theta_{L-1}, is equivalent to hd e0 + hn e1 >= 0 with hd = W - n_L + 1 >= 1 (region fact, checked), and no
rho occurs (a tail with an R1 term is an error in `lib/c1.RegionTop.parts` and `lib/c23.Tester`).
