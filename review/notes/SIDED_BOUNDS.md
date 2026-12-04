# The sided bounds of h_t used by every (C1) test, for every t (v2.13, Priority B2)

Status: analytic proof from Lemma S64 (proved for every t and n, notes/S64_STEP.md); the step and the base are finite
symbolic checks (`verify_premises.py`, section SIDED).

**Claim.** Let F_t be the bound of `lib/c1.Region.bounds` at the cut t (t = j - 1): for a direction d with components of
mixed sign, larger modulus Mx and smaller modulus mn, F_t(d) = X Mx + Z mn on the larger side and (X - 1) Mx + (Z + 1) mn
on the smaller side; for components of one sign, F_t(d) = X max|d_i| on the larger side and (X - 1) max|d_i| on the
smaller; the larger side is the side of the positive component (mixed) or of the positive sign (same sign) for t even, the
other for t odd. Here X_0 = n_0 + 1, Z_0 = n_0, X_t = (n_t + 1) X_{t-1} + [t odd] n_t, Z_t = (n_t + 1) Z_{t-1} + [t even] n_t
(the prefix chains X^, Z^ of notes/DOMAIN_LEMMA.md). Then h_t(d) <= F_t(d) for every t and d.

*Proof.* Invariants: Z_t >= 1 and X_t - Z_t >= 1 (both kept by one more tier, checked). F_t is positively homogeneous and
linear on each of the 8 cones between the axes and the diagonals (and continuous on them). Base: each of the nine points p
of H_0 has p.u <= F_0(u) on the 8 rays. Step: by Lemma S64, h_t(u) = max(n h_{t-1}(u) + max_j (n + [u_j > 0]) u_j,
(n + 1) h_{t-1}(-u) - n min(u_1, u_2)); both terms are increasing in h_{t-1}, so with h_{t-1} <= F_{t-1} each term is at
most a function that is linear on the same 8 cones, and the inequality to F_t is checked on the 8 rays as a polynomial in
n - 1, Z - 1 and X - Z - 1 with nonnegative coefficients (both parities of t). QED

**Uses.** This is the premise "sided bounds of h_{j-1}" of P144, P145, P146a, P146b_top, P146b_j1 (it was attributed to
Lemmas S64, S68 and Proposition S92 step 2); those lemmas' other contents (the canonical word of Lemma S68 and the dead-word
chain of Proposition S92) are not used by these rows.
