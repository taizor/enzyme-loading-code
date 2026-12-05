# General lemmas of v2.15-v2.16 (reusable; for the supplement)

Each lemma is stated for every length; the verifier that checks its finite hypotheses is named.

## L1. Segment charts (verify_charts.py, notes/CHARTS.md)

A segment of k >= 0 tiers is given by its odd and even X offsets (e, g) (X after = (1 + e + g) X before + e). In the
coordinates (first, other) of the parity of its first tier:
- free segments with >= 1 tier: first - other >= 1 (>= 3 when start and end have the same parity); even length: other >= 1;
- segments whose tiers are all <= m (>= 2 tiers): conv{V0, V1} + cone{D0, D1} with V0 = (5, 2), V1 = (4m + 1, 2),
  D0 = (1, 1), D1 = (2m + 1, 1) (same parity), V0 = (2, 1), V1 = (2m, 1), D0 = (1, 1), D1 = (2m, 1) (different parity);
- all-ones segments: the exact families (1 + v, 2 + 2v), (5 + 2v, 2 + v) (odd end) and their mirrors.
So every path quantity that is affine in each segment's offsets is >= 0 on the segment as soon as it is >= 0 at the two
vertices with the rays as free nonnegative parameters ("alternating offset regions").

## L2. Threshold domination (verify_wlemma.py, notes/WLEMMA.md)

With h the first largest tier of 0..j, x = h if n_h >= n_s else s, R = (n_L + 1) Z' + 2 (n_j + 1) X_{j-1}:
beta_x >= R for n_L < n_x, and max(beta_h, beta_s, beta_last) >= R for n_L >= n_x. Hence W* + 1 >= R.
Proof: every form and R are affine in each segment and in n_j, n_s, n_L (L1 charts are exact); n_L = 1 and the ends of
2 <= n_L <= n_x - 1 by coefficients; n_L = n_x + C by a branch-and-bound whose leaves are a form or a two-form positive
combination lambda_a f_a + lambda_b f_b >= 0 cancelling C (lambda the slopes; "threshold lower bound by positive combination").

## L3. Homogenization keeps the correlations (verify_nonexit.py CHARTS)

If a quantity q is affine in the coordinates of a group whose region is conv{V0, V1} + cone{D0, D1}, then with u >= 0,
t = 1 + u and N(u) = V0 + u V1 + t (S D0 + T D1), t q(N/t) = q(N) + q(0) u. Products of such quantities over several
groups carry tau = prod t_k. A polynomial test P(q_1, ..., q_r) homogeneous after multiplying by a power of tau keeps every
correlation between the groups (one parameter point per actual point; no interval relaxation), and a test polynomial in
(u, S, T, ...) with nonnegative coefficients is >= 0 on the closed region (V1 by continuity, u -> infinity).

## L4. Strengthened bound (verify_nonexit.py VALUE)

With V W1 = G(W1 - R), G(w) = Y^2 + Y w + (R + w)(w + Delta) - K X_j (1 + Y/(R + w)):
if M <= W* + 1, 2 M - R + Y + Delta >= 0 and G(M - R) >= 0, then V >= 0 at W* + 1. Sufficient tests: M >= Y and
G2 = Y^2 + Y w + M (w + Delta) - 2 K X_j >= 0, or M > 0 and H = M G(M - R) >= 0. M may be a rule form or a mixture
(la M_a + lb M_b)/(la + lb) <= max(M_a, M_b).

## L5. Shape classes (verify_nonexit.py COVER)

Every (path, j, s) with 1 <= j <= L - 3 belongs, by the parities of j, s, L - 1, s - j in {1, >= 2}, the length of S2 in
{0, 1, >= 2}, and the splits e2 = Q2 - 1 or <= Q2 - 2 (T even) and n_s = 1 or >= 2 (T odd, s even), to one of 37 classes,
each inside one of the 24 exit configurations, whose segment variables range over all integers >= 0.

## Why the archived runs are replaced

The 604 base runs and the split runs (73 bases, 142,536 words) checked kind (d) words of bounded length one base
configuration at a time, with interval relaxations that lose the correlation between the offsets of one segment; the 85
failing bases needed finer splits. L1-L3 parametrize every length at once and keep the correlations (one polynomial per
layout), L2 and L4 replace the search for a working domain by an explicit lower bound and a monotone value, and L5 replaces
the enumeration of bases by a finite classification of shapes valid for every length. Together: 1,989 layouts, 1,995
leaves, about 33 minutes, against the archived runs (C157_d1, C157_d1bnb, C157_cover).

## For the manuscript (Online Resource 1)

To be added to the proof of Proposition S134: L2 (with the equality cases (1, 1, 1, 2, 1, 1), j = 2, s = 3 and
(1, 1, 2, 1, 1), j = 1, s = 2), L4 with the value identity, L1/L3 as the chart method, L5 as the coverage; the domain
correction of v2.15 (beta_s alone is not enough) is already in the text.
