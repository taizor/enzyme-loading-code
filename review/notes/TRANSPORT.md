# The unified transport lemma (v2.14, Priority A)

Status: analytic proof; every step is a finite symbolic check in `verifiers/verify_transport.py` (about 3 minutes), from the
letter database only (nothing under code/). It closes rows L147 (Lemma S125), L149 (Lemma S127), L150 (Lemma S128), L152
(Lemma S130) and P156x (the extra 1 of Proposition S134), and gives Lemma S133, the start for j even, the kappa bound,
Corollary S129 and the kind (d) shrink of Proposition S134 for every length.

## 1. Setting

A dead letter (g, v1, v2) on a tier of size n is one of the 24 single-variable middle generators (C0, C1, FC, X; six each).
In the S53 convention its KU and PU level-2 blocks are D_{g,v} (checked against the database), so a transported left vector
has

- U block (lead l_0): r = l_2/l_0 -> g r + v2 - v1 r1, with r1 = l_1/l_0;
- K block (lead l_4): r = l_5/l_4 -> g r - v1 + v2 r1, with r1 = l_3/l_4;

and |r1| <= rho (Lemma S125), unchanged along the word. The invariant interval at tier t is [-A_t, B_t]:

| block | t even | t odd |
|---|---|---|
| U | A = D(X_t - 1) + kappa_t, B = D X_t + kappa_t | A = D X_t + kappa_t, B = D(X_t - 1) + kappa_t |
| K | A = D X_t + kappa_t, B = D(X_t - 1) + kappa_t | A = D(X_t - 1) + kappa_t, B = D X_t + kappa_t |

with X_{t+1} = (n + 1) X_t + [t + 1 odd] n and kappa_{t+1} = (n + 1)(kappa_t + rho); X_t >= 2, D >= 1.

## 2. The lemma

**Affine rule.** If r lies in [-(A_t - s_lo), B_t - s_hi] (shrinks of any sign), the image lies in
[-(A_{t+1} - s'_lo), B_{t+1} - s'_hi] with s'_side = |g| s_side~ + mu_side, where side~ is the same side for g >= 0 and
the other side for g < 0, and mu = (mu_lo, mu_hi) is the *margin* of the letter: the distance from the image of the full
interval to the interval at t + 1. (Symbolic identity for every letter, block and parity: 96 cases.)

**Margins.** The 192 margins (2 blocks x 24 letters x 2 parities x 2 sides) are explicit polynomials in n, X, D, kappa,
rho (for example FC:10/01 in the U block, even source, upper side: D(X - 1) + 2Dn + kappa + rho - 1). All statements
below are coefficient tests in n - 1, X - 2, D - 1, kappa, rho:

| statement | claim on the margins | cases |
|---|---|---|
| Lemma S127 | mu >= 0 | 192 |
| Lemma S128 | non-carriers: mu >= D(X - 1) - 1; >= D(X - 1) except FC:00/10 (U, upper) and C1:01/10 (K, lower) for an even source, short by 1 - n(D - 1) - kappa - (n + 1) rho; C0 non-carriers with n >= 2: mu >= 2D(X - 1) | 176 + 32 |
| Lemma S130 | C0 non-carriers with n = 1: mu >= D(X - 1) | 32 |
| Lemma S133 | carriers C0:10/00, C0:10/01: g = -(n + 1), mu >= 0, and mu >= 2n on the U upper (K lower) side for an even source | 4 |
| P156x | non-exit non-carriers (U: X, C1, C0; K: X, FC, C0) on the side of the target that carries D X: mu >= D(X - 1) + 1, except C0:00/01 (U) and C0:01/00 (K) with n = 1 on an even target tier, where the excess over D(X - 1) is exactly (D - 1) + kappa + rho (epsilon = 0) | 64 |

**Start (rows of Lemma S125 at the rise tier j).** For j odd the box of Lemma S125 is the interval with kappa_j = 0. For j
even it is [-D X_j, D X_j], the interval with one side enlarged by D (s = -D on the U lower, K upper side); from it every
letter maps into the interval at j + 1 with kappa_{j+1} = (n + 1) rho, non-carriers shrink by D(X - 1) - 1 (exactly
D(X - 1) except the same two exit letters), C0 non-carriers as in Lemmas S128 and S130, and the D X side (odd target) gets
the extra 1 (96 + 88 + 16 + 32 cases).

**kappa.** kappa_t <= 2 rho (P_t - 1) with P_t = prod_{j<k<=t}(n_k + 1), so kappa_{L-1} < 2 P rho (one-step symbolic).

**Propagation (every length).** Through carriers (g = -(n + 1)) a two-sided shrink is multiplied by n + 1 and the sides
exchange; X_i - 1 >= (n_i + 1)(X_{i-1} - 1). This gives Corollary S129 and the bound D(X_j - 1) m_c of Lemma S130. For the
kind (d) words whose last non-carrier is the non-exit letter on tier s, the shrink at the lower U end (upper K end) at L - 1 is

S >= (D(X_{s-1} - 1) + [T odd] eps) Q_3 + [T even] 2 e_3,

with Q_3 = prod_{k>s}(n_k + 1) and e_3 = X_{L-1} - Q_3 X_s: the D X side of tier s reaches that end iff T is odd, the room
2 n_u of a carrier on an odd tier u reaches it iff T is even (both checked by enumeration of the parities), and the closed
form follows from the recursion F' = (n + 1) F + 2n [t + 1 odd] (symbolic).

**Regression.** 4,800 (word, block) cases with exact rational D, rho and the composed similarity of the actual word: the
corners of the start box map into the interval at L - 1, and the kind (d) shrink holds.

## 3. Lemma S125 (row L147)

For each of the 219 two-variable middle letters (level-1 -> level-2 blocks in the S53 convention), each level-2 row (lead 0,
4 or 8), each other coordinate, each sign and each group U, K, P: lam_g >= 0 and T lam_g - A_g >= 0 at the four corners of
(gamma, theta), as polynomials in n - 1, X - 2 and W + 1 - 8nX with nonnegative coefficients (4,286 cases = 934 lead bounds
+ 3,352 box bounds; 48 entries of indefinite sign are bounded by their absolute coefficients); every nonzero row has a lead
bound with a positive constant term, so l_0, l_4, l_8 > 0. The domain W + 1 >= 8 n_j X_{j-1} for j <= L - 3 is proved:
X_{j-1} = Pi_j + d_j - [j odd] <= c_j + 2 d_j, M_j >= 4, so beta_j >= 2 n_j M_j (c_j + 2 d_j) >= 8 n_j X_{j-1}, and
beta_j >= delta_j + 1 (with c_j + 2 d_j >= 1), so W* + 1 > beta_j. Premises: SIDED (the level-1 U ratios) and S78-S109
(Lemma S101: gamma <= 1/(W + 1 - 2X), theta <= 2X/(W + 1 - 2X)).

## 4. Remark on the archived check of P156x

In code/ksp_transport.py the target shifts SHXLO and SHXHI are applied only inside the branch DEFECT = 1, and the archived
command of row P156x does not set DEFECT. That command therefore tested Lemma S127 for the X and C1 letters (48 cases), not
the extra 1 (a class C binding error of the archived evidence). The statement itself is true: section DXPLUS above proves it
for every letter and both blocks, with the exception epsilon = 0 stated in the paper.
