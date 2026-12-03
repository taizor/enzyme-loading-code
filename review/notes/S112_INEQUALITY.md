# The remaining inequality of Lemma S112 / Proposition S113: delta - beta <= n_L X_{L-1} for even T (v2.11, Priority B)

Status: analytic proof for every length. The identity and the positivity of the bracket are checked symbolically, and
the statement by regression at 200 random size vectors (T = 4..12), in `verify_premises.py` (section S112). Until v2.10
this inequality was checked by regression only (notes/P144_CORE_D1.md, premise table).

**Setting.** T even, so L = T - 1 is odd and L - 1 is even; L >= 3. pr(a, b) = prod_{a <= u <= b}(n_u + 1), all n_u >= 1.
The main last form of Lemma S112 has
beta = G h + n_L (2e' + n_{L-1} + 2), h = n_L (n_{L-1} + 1) + 1, delta = (2 n_L + 1) G + 2 n_L f' (n_{L-2} + 1), with
G = sum_{even j <= L-3} n_j pr(j + 1, L - 2), e' = sum_{odd j <= L-2} n_j pr(j + 1, L - 1),
f' = 1 + sum_{odd j <= L-4} n_j pr(j + 1, L - 3).

**Claim.** n_L X_{L-1} - (delta - beta) > 0; in particular delta - beta <= n_L X_{L-1}.

*Proof.* 1. X_{L-1} = 1 + n_{L-1} + (n_{L-1} + 1) G + 2 e'. Unrolling the chain of Lemma S68 gives
X_{L-1} = pr(0, L - 1) + sum_{odd s <= L-1} n_s pr(s + 1, L - 1) = pr(0, L - 1) + e' (L - 1 is even), and
pr(0, L - 1) = 1 + sum_{u <= L-1} n_u pr(u + 1, L - 1) = 1 + n_{L-1} + (n_{L-1} + 1) G + e' (the term u = L - 1; the even
u <= L - 3, where pr(u + 1, L - 1) = (n_{L-1} + 1) pr(u + 1, L - 2); the odd u <= L - 2).

2. Direct expansion: n_L X_{L-1} - (delta - beta) = n_L B with
B = 2 G n_{L-1} + 2 n_{L-1} + 3 + 4 e' - 2 f' (n_{L-2} + 1).

3. Put Sigma = sum_{odd j <= L-4} n_j pr(j + 1, L - 2) >= 0. Then f' (n_{L-2} + 1) = n_{L-2} + 1 + Sigma, and, since L - 2 is
odd, e' = n_{L-2}(n_{L-1} + 1) + (n_{L-1} + 1) Sigma = (n_{L-1} + 1)(n_{L-2} + Sigma). With n_{L-1} = 1 + u1,
n_{L-2} = 1 + u2 (u1, u2 >= 0), G, Sigma >= 0, B is a polynomial in (u1, u2, G, Sigma) with positive coefficients (checked;
its constant term is 2 + 3 + 8 - 4 = 9). So B >= 9 > 0. QED

**Use.** With Lemma S112 (beta - n_L X_{L-1} = G + n_L) this is the step "delta - beta <= n_L X_{L-1} <= r + 1 at the largest
root r" of Proposition S113 (W* + 1 >= beta - 1 for even T), used by the K3 region of P144 and P145. The other inputs of
that step (the last-form coefficients of Lemma S112, Theorem 25) remain hand proofs of the paper.
