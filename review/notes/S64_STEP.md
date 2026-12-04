# Lemma S64 (the two-ended recursion of the U ratios) for every t and n (step v2.12, base v2.13)

Status: the step t - 1 -> t (t >= 2, under a = h_{t-1}(u) >= 0 and b = h_{t-1}(-u) >= M(u)) is reduced to finitely many
polynomial inequalities in n - 1, all checked symbolically for every n >= 1 (`verify_premises.py`, section S64). Since
v2.13 the base t = 1 is checked the same way from the nine points of H_0 (below), so the lemma is proved for every t.

**Reduction.** Every single-variable letter acts as y -> g y + v, so it contributes g a + v.u (g > 0) or |g| b + v.u (g <= 0)
to h_t(u). With c1 = n a + max_j (n + [u_j > 0]) u_j and c2 = (n + 1) b - n m(u), m(u) = min(u_1, u_2):
* g > 0: if g <= n and v.u <= max_j (n + [u_j > 0]) u_j, the contribution is at most c1 (a >= 0);
* g <= 0: if |g| <= n + 1 and v.u <= (n + 1 - |g|) M(u) - n m(u), it is at most c2 (b >= M).
Both inequalities are between positively homogeneous functions of u that are linear on each cone between consecutive
rays among the axes and the diagonals: (n + [u_j > 0]) u_j is continuous across u_j = 0, M and m change only on the
axes and diagonals, and in the open quadrants (+, -) and (-, +) the two terms of the max do not cross (one is positive,
the other negative), while in (+, +) and (-, -) they cross on the diagonal. So each inequality holds for every u iff it
holds on the 8 rays (+-1, 0), (0, +-1), (+-1, +-1). For each of the 37 letter maps of the database (the 28 maps of the
lemma and the diagonal letters) and each ray, the inequality is a polynomial in n - 1 with nonnegative coefficients
(296 checks). Attainment: the letters with ratio +n and offsets (n + 1) e_j, n e_j (C1:01/10, FC:00/10, X:01/10, X:00/10)
give max_j (n + [u_j > 0]) u_j exactly, and the carriers give c2. Finally c2 >= (n + 1) M - n m >= M when b >= M, so
h_t(+-u) >= M(u) is passed on. Hence h_t = max(c1, c2) and h_t >= M for every t >= 2 once they hold at t = 1.

**Uses.** Lemma S68 (sided bounds and the killers after the carriers) and Proposition S92 step 2, used by every (C1)
verification (P144-P146). With this step, the remaining hand parts of S64/S68 are the base t = 1 and the bookkeeping of
Lemma S68 (the beta recursion and the comparison of p_t, q_t), which the paper proves in a few lines.

## Base t = 1 (v2.13)

H_0 = {(0, 0), (+-n0, -+n0), (1, 0), (0, 1), (n0 + 1, -n0), (-n0, n0 + 1), (1 - n0, n0), (n0, 1 - n0)} (the statement of the
lemma). On each of the 8 cones between consecutive rays (axes and diagonals) M and m are linear, so a linear inequality
holds on the cone iff it holds on its two bounding rays; each check is a polynomial in n0 - 1 with nonnegative coefficients.
* (0, 0) is in H_0, so a = h_0(u) >= 0 for every u.
* On the 6 cones where u has a negative coordinate, one point p of H_0 satisfies -p.u >= M(u) on the whole cone, so
  b = h_0(-u) >= M. The step then applies verbatim at t = 1.
* On the 2 cones with u >= 0, a >= p*.u with p* = (n0 + 1, -n0) (u1 >= u2) or (-n0, n0 + 1) (u1 <= u2), and
  p*.u + p.u >= M for each of the nine p, so a >= b + M. Here c1 = n a + (n + 1) M, and every map is at most max(c1, c2):
  ratio +n and n - 1 as in the step (a >= 0); the carriers give c2; every other map with g <= 0 gives
  |g| b + v.u <= |g| b + (n + 1 - |g|) M - n m (the letter-ray inequality) <= n b + (n + 1) M <= c1, since |g| <= n,
  b >= 0 and m >= 0. Finally h_1(u) >= c1 >= M, and h_1(-u) >= c2 >= M by the first case applied to -u.
