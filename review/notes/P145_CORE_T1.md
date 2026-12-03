# P145 and P145_c2 / Proposition S123: the top-tier kind (d) (v2.11)

Status: independently verified (`verify_core_t23.py` for (C2)/(C3), no certificate; `verify_core_t1.py` with
`certificates/core_t1.json` for (C1)), from the letter database; nothing under `code/` is used. The parametrization
(P145_par) is proved for every length (notes/TOP_PARAMETRIZATION.md). Premises: at the end, with their status.

## The tails

Proposition S123: 1 <= j <= L - 5; the letter on tier L - 1 (size m) is one of the twelve off-diagonal X, C1, FC letters
with g = +-n (the six off-diagonal ones with g = 0 are left out); below it the alternating word S1 on tiers j + 1..L - 2
(at least three tiers). Generator (Lemma S99 (d), letter on tier L - 1): D_{S1}(D_l c_dead + c_kp e_l(zeta)), zeta at the
four corners (+-theta_{L-1}, +-theta_{L-1}) for FC and C1. `lib/core_t.tails_t` builds 47,040 nonzero tails; SETUP checks
each generator against the actual level-2 block of its letter (size m) applied to the dead column with KP part
r0 (zeta, 1), followed by D_{S1}. theta_{L-1} = (n_L + 1)/(W - n_L + 1) is exact, so every test linear in theta_{L-1}
becomes a polynomial test after multiplying by hd = W - n_L + 1 >= 1, and no rho occurs (a tail with an R1 term is an
error).

## (C2) and (C3): P145_c2

12,096 distinct K rows and 12,096 distinct P rows (the archived counts); the P rows are exactly the mirror images of the
K rows (Lemma S72), and the eight similarities of each region (Lemma S108 for S1: sign, p at plo or phi, both coordinate
orders) are closed under V1 <-> V2, so (C3) on the P rows is (C2) on the K rows. This K/P exchange is the reduction the
archived program already used; it is applied once and no other symmetry is used. New in v2.11: the exact theta turns each
of the 32 cases of a row (8 similarities x 4 signs) into one coefficient test, hd A + hn B >= 0, with no rho bounds and
no choice to certify, so the verifier recomputes every case (status INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED). Regions:
gen (X_{j-1} >= 4), j1n1 (j = 1, n_0 = 1), j1n2 (j = 1, n_0 = 2), with the box constants of Proposition S109 (premise).
The family M >= 0 of lib/core_d.domain contains a two-tier S1 as well, so this run also covers the (C2) part of
Proposition S124(a) (P146a; not claimed as a v2.11 row).

## (C1): P145

19,920 distinct U parts (f, u1, u2) with u1 or u2 nonzero, closed under the mirror (f, u1, u2) -> (f, u2, u1) with
V1 <-> V2, without fixed points: 9,960 representatives, the archived count per class. The archived program already
tested one U part per pair (9,960 per class, 19,920 cases per class); v2.11 uses the same reduction, once: 2 x 9,960
representative cases per class, standing for 4 x 9,960 cases. The test is lib/c1.Region.case (sided bounds of h_{j-1},
strip test) with the region class `lib/c1t.RegionTop`: S1 in the (E, F) family, the whole word (P, p), theta_{L-1} exact.

Regions (each W + 1 >= B with B <= W* + 1 for every size): Bj = beta_j, BL1x = beta_{L-1}, K3 (beta_L for odd T, at
most beta - 1 for even T), Mix = (3 Bj + K3)/4. Result of the search (`generators/gen_v211_core_t1.py`, 3,843 s):

| class (j, T) | Bj | BL1x | K3 | Mix | failures |
|---|---|---|---|---|---|
| odd, odd | 19,548 | 372 | 0 | 0 | 0 |
| odd, even | 19,605 | 315 | 0 | 0 | 0 |
| even, odd | 19,524 | 396 | 0 | 0 | 0 |
| even, even | 19,314 | 606 | 0 | 0 | 0 |

**Why Bj, and why BL1x for the rest.** In every case that Bj leaves (sample of 20 per class), every negative monomial of
the failing coefficient test contains Mt = m - 1, m = n_{L-1} the size of the tier of the letter: the deficit lies in the
direction of a large top letter. Bj = beta_j grows with m only through P = (m + 1) P1, while beta_{L-1} = m (X_{L-2}(n_L + 1)
+ ...) with X_{L-2} ~ (n_j + 1) P1 X', so beta_{L-1}/beta_j ~ m (n_j + 1)/((m + 1) n_j), which exceeds 1 exactly when
m > n_j. This is the structure of P144, where the letter sits on tier j + 1: there every negative monomial of a Bj
failure has degree 1 or 2 in N1 = n_{j+1} - 1 (and at most 1 in A = n_j - 1), and Bj1x = beta_{j+1} (larger than beta_j
when n_{j+1} > n_j) closes all of them but three. Those three (class odd/even) have deficits in the joint direction of
E, n_L and the prefix (monomials A N1^2 E^2 C^2 N0^2 ...), where K3 = beta_L ~ n_L X_{L-1} is the largest region. In
P145 no case needs K3 or Mix, so neither is used, and no rho bound occurs (theta_{L-1} is exact).

## Compression (Priority C)

* **Exact theta.** One coefficient test per case instead of the strip lemma with rho lower bounds (P145_c2 and P145).
* **Prefix relaxation (new, proved).** The test depends on the prefix only through X', Z'; the original region maps into
  {Z' = 1 + Zt, X' = Z' + 1 + D: Zt, D >= 0} (notes/TOP_PARAMETRIZATION.md section 4), so the relaxed test implies the
  original one. The regions shrink from 288 to 144 terms and the (C1) run is about five times faster.
* **Not adopted.** Smaller regions B' <= B (dropping terms of B, a valid relaxation since B - B' has nonnegative
  coefficients) fail on every pilot case, even when only the terms with N0 are dropped: the coefficient test uses the
  exact cancellation between the sided bound X' M and the matching terms of W. A rho bound does not occur at all.

## Premises and their status

| premise | status |
|---|---|
| Lemma S108 for every length; the S1 family (E, F) for >= 3 tiers; the whole word (P, p) | proved (notes/SIMILARITY_LEMMA.md, notes/TOP_PARAMETRIZATION.md; `verify_premises.py` S108, TOP) |
| Bj = beta_j | proof as for P144 (DOMAIN_LEMMA steps 4-5 with k = j), with the whole word (P, p) of TOP_PARAMETRIZATION section 2; regression |
| BL1x = beta_{L-1} | DOMAIN_LEMMA with k = L - 1: X_{L-2} split at j over S1 (X'(n_j + 1)P1 + [j odd](n_j P1 + q1) + [j even] p1, the same split as for X_{L-1} with S1 in place of the whole word), Z_{L-2} = 2 Pi_{0..L-2} - 1 - X_{L-2} with 2 (n_0 + 1) Pi = X' + Z' + 1; regression |
| K3 = beta_L (odd T), K3 <= beta - 1 (even T) | the proofs of P144 (notes/P144_CORE_D1.md) with the whole word of tiers j + 1..L - 1; pr(j + 2, L - 2) >= 2 holds for j <= L - 5; regression |
| delta - beta <= n_L X_{L-1} (even T) | proved for every length (notes/S112_INEQUALITY.md; `verify_premises.py` S112) |
| last-form coefficients and W* + 1 >= beta_L, beta - 1 (Lemma S112, Proposition S113) | hand proof of the paper |
| prefix relaxation (Zt, D) | proved (containment; TOP_PARAMETRIZATION section 4) |
| sided bounds of h_{j-1} (Lemmas S64, S68, Proposition S92 step 2) | hand proofs of the paper |
| theta_{L-1} exact (Proposition S123), Lemma S99 (d) generator formula | hand proofs; the formula against the letter blocks is checked (P145c2-SETUP) |
| Lemma S78, box constants of Proposition S109 | hand proofs of the paper |
| Lemma S126 | proved for every n, P (notes/S126_POLYTOPE.md) |
