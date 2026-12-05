# D1_G: the non-exit letters of kind (d) (row C157_d1), v2.16

Verifier: `verifiers/verify_nonexit.py` (library `lib/d1g.py`; uses `lib/exitd.py`, `lib/wlemma.py`, `lib/domains.py`;
nothing under `code/`). Negative tests: `tests/test_nonexit.py`.

## 1. Statement

In each of the 24 exit configurations of `lib/exitd.py` (the J1 copies are the S0 = S1 = 0 specializations of the others),
every non-exit (column, block) part of the 16 last generator columns has a nonnegative value at W + 1 = W* + 1. The value is
the one of the kind (d) model of `verify_exit.py`: the transport shrink of notes/TRANSPORT.md and kappa_{L-1} <= 2 rho (P - 1).

## 2. The six parts that close on a domain

last-246, last-250, last-168, last-174 (|x2| = 1) and last-251, last-183: in every configuration each block has nonnegative
coefficients (in n_L - 1 and W - n_L) on one of the domains beta_s, beta_last, beta_main, beta_j, beta_{j+1}, beta_0, which
are lower bounds of W* + 1 (S134_domains). Section SIX of the verifier (144 block tests).

## 3. The value of the four tight parts (VALUE)

For last-247 U and last-181 K, with W1 = W + 1, c = n_L, Y = 2 (n_j + 1) X_{j-1}, Z' = X_{L-1} - Q3 (X_{s-1} - 1) - [T even],
R = (c + 1) Z' + Y, K = 2 (c + 1)(P - 1) + c, Delta = (c + 1) eps Q3 (T odd) or 2 (c + 1) e3 (T even), D = 1 + Y/W1,
rho = D X_j / W1, the model value is exactly (polynomial identity in every configuration)

    V = W1 - c rho - (c + 1)(D Z' + 2 (P - 1) rho) + Delta;

last-255 U and last-175 K equal V + c + c rho. Then (identities)

    V W1 = G(w) = Y^2 + Y w + (R + w)(w + Delta) - K X_j (1 + Y/(R + w)),   w = W1 - R,
    dG/dW1 = 2 W1 - R + Y + Delta + K X_j Y / W1^2,
    M G(M - R) = H(M) = M (Y^2 + Y w + M (w + Delta)) - K X_j (M + Y),
    G(M - R) - G2(M) = K X_j (M - Y)/M,   G2 = Y^2 + Y w + M (w + Delta) - 2 K X_j.

**Lemma (strengthened bound).** If M <= W* + 1 and MONO: 2 M - R + Y + Delta >= 0, and G(M - R) >= 0 (e.g. M >= Y and
G2(M) >= 0, or H(M) >= 0), then V >= 0 at W* + 1.
Proof: K, X_j, Y >= 0, so dG/dW1 >= 2 W1 - R + Y + Delta, which is >= 0 on [M, W* + 1]; G(W* + 1 - R) >= G(M - R) >= 0
and V = G / W1.

M is a rule form (beta_h, beta_s, beta_last; beta_main for even T through the LASTEVEN quotient bound of verify_wlemma) or a
mixture (la M_a + lb M_b)/(la + lb) with la, lb >= 0 and la + lb > 0 (a constant pair, or the slopes in n_L of
M_b - R and R - M_a with a positive constant term), which is at most max(M_a, M_b) <= W* + 1.

## 4. Homogenized charts (HOMOGENIZATION)

The charts are those of the threshold lemma (notes/WLEMMA.md, notes/CHARTS.md): n_h = m in {1, 2, 3 + M}, h the first largest
tier of 0..j; P = tiers 0..h-1 (sizes <= m - 1), R2 = h+1..j-1 and n_j (sizes <= m), the middle and S2 free (CH-START),
ones families (CH-ONES); case H (n_s <= n_h) and case S (n_s > n_h); regions A (c = 1), B (2 <= c <= n_x - 1), C
(c = n_x + C). A bounded group (a segment of >= 2 tiers <= m, one tier of size in [1, m], n_j, n_s in case H, c in region B)
is conv{V0, V1} + cone{D0, D1} (CH-REGION), and is parametrized by u, S, T >= 0 (reals):

    N(u) = V0 + u V1 + (1 + u)(S D0 + T D1),   point = N(u)/(1 + u)

(u = 0 gives V0 + cone; V1 + cone is the limit u -> infinity and follows by continuity). The u^0 and u^1 coefficients of N
are exactly the two vertex charts of `lib/wlemma.seg_regions` (checked), so the new region equals the original one.

Every atom q in {Y, R, M, X_j, P_j, Q3, e3, c} is affine in the raw variables of each group (checked for every layout and
form), so (1 + u) q(point) = q(N) + q(0) u; with tau = prod (1 + u_k) every homogenized atom is tau q. The tests
multiply out with no denominator: tau^2 MONO, tau^3 G2, tau^4 H, with Delta~ = (c~ + tau) eps Q3~ or 2 (c~ + tau) e3~ and
K~ = 2 (c~ + tau)(P~ - tau) + c~ tau. A polynomial in (u, S, T, ...) with nonnegative coefficients is >= 0 on the orthant
(Bernstein-type sufficient condition). Checked at random rational barycentric points: homogenized atoms = tau q and the
scaled tests = tau^k times MONO, M - Y, G2, H (270 exact checks).

## 5. Regions (FOUR-BLOCKS)

1,989 layouts (m1: 172, m2: 818, m3: 999; A, B, C), equal to an independent constraint list of the threshold-lemma charts
(COVERAGE), with the threshold comparisons checked per layout (n_s >= n_h + 1 in case S, n_s in [1, n_h] in case H,
c in [2, n_x - 1] in region B, c = n_x + C in C, bounds m - 1 for P and m for R2, n_j). Each layout is closed by a leaf
test (form x first, then the other forms, fixed mixtures 1:1, 1:2, 2:1, 1:4, 4:1, 1:8, 8:1, slope mixtures) after a
branch-and-bound var = 0 | var -> var + 1 on integer parameters only (n_s offset B, n_L offset C, free-segment offsets SS,
TS, SM, TM); barycentric and cone parameters are never split. Every leaf is re-checked with the verifier's own formulas, and
the leaves of a layout must form a complete branch tree. m3 uses G2 only (H not needed).

## 6. Equality structure

The threshold lemma has equality beta_s = R at the sizes (1, 1, 1, 2, 1, 1), j = 2, s = 3 and (1, 1, 2, 1, 1), j = 1,
s = 2 (notes/C157_D2.md 7). There w = 0 and G(0) = Y^2 + R Delta - K X_j (1 + Y/R) is not the binding quantity: the
leaves use G2 or H at M = beta_x with the Delta and Y^2 terms. The smallest G/W1^2 over the regression set is printed by
the verifier (NX-REGRESS).

## 7. What this closes and what is left

Closed: C157_d1 for the non-exit letters in the 24 base configurations of the model (all 10 parts). Not closed by this
note: the coverage of the archived kind (d) split runs by these configurations (C157_cover, 73 bases) and the
branch-and-bound split rows (C157_d1bnb); kinds (b), (c); S134/S135 completion.

## 8. Connection audit (v2.17)

Per leaf the following is guaranteed by `verify_nonexit.py` (and by `verify_kindbc.py` for kind (c), with Delta = 0):

| step | where it is checked |
|---|---|
| definitions of W1, M, R, Y, Delta, K, X_j, P_j, Q3, e3 | model identity per configuration (VALUE-MODEL); chart atoms of lib/wlemma.Path = definitions on explicit paths (REGRESS, 3,805 cases) |
| M <= W* + 1 | forms of each layout = beta_h, beta_s and the last form written in the verifier (THRESHOLD: lower-bound forms); beta_i <= W* + 1 (S113-WSTAR), last form <= beta_last or beta_main (LASTEVEN; REGRESS); mixtures with la, lb >= 0, la + lb > 0 |
| monotonicity from M to W* + 1 | MONO tau^2 (2 M - R + Y + Delta) >= 0 re-checked at every leaf; dG/dW1 >= 2 W1 - R + Y + Delta (VALUE identity) |
| G2 / H | G2 only with M - Y >= 0 (re-checked); H only with M > 0 (nonnegative coefficients and positive constant term, v2.17) |
| removed denominators | tau = prod (1 + u_k) > 0; la + lb > 0 (constants or positive constant term); W1 > 0; M > 0 for H |
| integer splits | only B, C, SS, TS, SM, TM (STRUCTURE checked before any search; re-check rejects others); complete branch trees |

Negative tests (tests/test_nonexit.py, 13 cases) include the branch on u_b (now rejected by STRUCTURE in seconds), a wrong
normalization of Y, and a last form that is not a lower bound.
