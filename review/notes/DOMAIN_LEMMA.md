# Domain lemma for Propositions S122-S124 (C5, v2.7)

**Result.** For every T >= 4, every size vector n_0, ..., n_L >= 1 (L = T - 1) and every admissible j, the right-hand
sides of the domain conditions of Online Resource 1 are **exactly** the coefficients beta_i of the rule forms of
Theorem 25:

* Bj1x (Proposition S122): n_{j+1} P''(X_j (n_L+1) + Z_j + n_L + 1 - n_L[j odd]) + s'  =  beta_{j+1};
* BL1x (Proposition S123): m (X_{L-2}(n_L+1) + Z_{L-2} + n_L + 1 - n_L[T even])  =  beta_{L-1};
* B0x (the tier-0 domain checked by `code/ksp_d1b_domcheck.py`, not used in the text)  =  beta_0 (j >= 1).

and the largest root W_i of Q_i(W) = (W+1)^2 - beta_i (W+2) + delta_i satisfies W_i + 1 > beta_i. Since W* >= W_i
(W* is the largest root over all forms of Theorem 25), every domain condition holds strictly for all W >= W*. This
replaces the finite check of the row P144_dom (600 random sizes per domain) by a proof for all sizes and all T, j and
parity classes. It does **not** settle the coefficient tests of P144 / Propositions S122-S124 themselves.

## Notation

pr(a, b) = prod_{a<=u<=b}(n_u + 1) (empty product 1); Pi_k = pr(0, k-1); M_k = pr(k+1, L-1); P_k = pr(k, L) = M_{k-1}(n_L+1)
for k <= L; c = n_L; X^_k = Pi_k + sum_{odd s<k} n_s pr(s+1, k-1), Z^_k = sum_{even s<k} n_s pr(s+1, k-1);
S_k = sum_{k<u<=L-1} n_u w_u with w_u = P_{u+1} = (c+1)M_u if u = L-1 (mod 2), else w_u = M_u.

## Steps (each a short identity; the verifier checks each step symbolically)

1. *Telescoping.* n_u M_u = M_{u-1} - M_u, so sum_{k<u<=L-1} n_u M_u = M_k - 1. Likewise sum_{s<k} n_s pr(s+1, k-1) = Pi_k - 1,
   hence X^_k + Z^_k = 2 Pi_k - 1.
2. *Recurrences.* X^_{k+1} = (n_k+1) X^_k + [k odd] n_k and Z^_{k+1} = (n_k+1) Z^_k + [k even] n_k. The prefix
   parametrization of the text, X' = (n_0+1)Pi° + S_0 and Z' = n_0 Pi° + S_1, is X^_j, Z^_j; so X_j = X^_{j+1},
   Z_j = Z^_{j+1}. The word parametrization of BL1x gives X_{L-2} = X^_{L-1} (the odd-offset sum p_1 is the class of
   u = j+1 (mod 2), so [j even] p_1 + [j odd](a P_1 + q_1) is the sum over odd u).
3. *d and X.* d_k = X^_k - Pi_k + [k odd] (induction: both sides satisfy the recurrence of d, using
   (-1)^k - [k even] = -[k odd]).
4. *Bracket.* With X = X^_k, Z = 2 Pi_k - 1 - X and the subtracted term n_L [k even] (k = j+1: [j odd]; k = L-1:
   [T even]): X(c+1) + Z + c + 1 - c[k even] = c(X + 1 - [k even]) + 2 Pi_k = c(d_k + Pi_k) + 2 Pi_k
   = Pi_k(c+2) + c d_k. Multiplied by n_k M_k this is beta_k - S_k, because
   c_k M_k (c+2) + 2 d_k P_{k+1} = M_k((Pi_k - d_k)(c+2) + 2 d_k (c+1)) = M_k(Pi_k(c+2) + c d_k).
5. *Suffix.* e_1 and q (Bj1x) are the sums of n_u M_u over u > k with u = k and u != k (mod 2) (by 1). S_k gives weight
   c+1 to the class u = L-1 (mod 2), which is the class of k iff (j even) = (T odd); the text's s' puts c+1 on q
   exactly when (j even) != (T odd). So s' = S_{j+1}. For BL1x, S_{L-1} = 0 (empty sum) and P'' is replaced by
   M_{L-1} = 1. For B0x the parity split of p_0, q_0 is the same argument over u >= 1 (needs j >= 1).
6. *The root.* beta_i - delta_i = n_i M_i c (Pi_i + d_i) + S_i - M_i + 1 (direct, from P_{i+1} = M_i(c+1)).
   |d_i| <= Pi_i - 1 (induction: |d_{i+1}| <= (n_i+1)(Pi_i - 1) + 1 = Pi_{i+1} - n_i), so Pi_i + d_i >= 1; and
   S_i >= sum n_u M_u = M_i - 1 (w_u >= M_u, then step 1). Hence beta_i - delta_i >= n_i n_L > 0. With x = W + 1,
   Q_i = x^2 - beta_i x + (delta_i - beta_i); at x = beta_i it equals delta_i - beta_i < 0, so the larger root satisfies
   W_i + 1 > beta_i (and the roots are real). QED

## Ranges

Bj1x: the identity holds for 1 <= j <= L-2 (the text uses 1 <= j <= L-4). BL1x: 1 <= j <= L-3 (text: j <= L-5).
B0x: 1 <= j <= L-2. Empty products and sums (short suffixes, j+1 = L-1) are covered by the conventions above.

## Evidence

* the proof above (analytic);
* `verify_phaseC.py`, section DOM: each step as a symbolic identity in free symbols (both parities where a bracket
  occurs); the three identities as polynomial identities in n_0..n_L for T = 4..10 and every j (regression); the
  inequality W_i + 1 > beta_i through Q_i(beta_i) < 0 at 600 random sizes per domain, as in the archive (regression);
* one-off cross-check (not in the verifier): the rule forms implemented from the statement of Theorem 25
  (`review/lib/domains.py`) equal `code/ksp_rule.rule_forms` for T = 3..8.
