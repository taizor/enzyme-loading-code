# P144 / Proposition S122: (C1) for the four-letter kind (d) (v2.10)

Status: independently verified (`verify_core_d1.py`, certificate `certificates/core_d1.json`) from the letter database and
the kind-(d) tails of v2.9; nothing under `code/` is used. Premises: listed at the end with their status.

## What is tested

The U parts (f, u1, u2) of the 12,960 kind-(d) core tails (`lib/core_d.py`): 5,580 distinct with u1 or u2 nonzero (the
archived count). (C1) at the cut t = j - 1 is f - h_t(d) >= 0, d = -(u1, u2), with h_t replaced by the sided bounds
(lib/c1.py docstring), for 0 <= theta <= P''/(W - P'' + 2), rho >= (W - P'' + 2)^2, at the two similarities of the
class (notes/SIMILARITY_LEMMA.md), in the four parity classes of (j, T). A case passes when it passes on one region
W + 1 >= B with B <= W* + 1 for every size: Bj, Bj1x, K3, or Mix = (3 Bj + K3)/4.

## Compression

* **Mirror.** The U parts are closed under (f, u1, u2) -> (f, u2, u1) with V1 <-> V2 (Lemma S72), with no fixed point;
  the two similarities of a class are exchanged; the test is symmetric in d1, d2. So one U part of each pair suffices:
  22,320 representative cases instead of 44,640.
* **Strip test.** The rho lower bound hd = W - P'' + 2 (instead of hd^2) settles every case that needs a rho bound and is
  about sixteen times cheaper; hd^2 is kept as the last resort. A sample-point evaluation refuses hopeless
  coefficient tests early (it never certifies). Sign tests whose four coefficient polynomials are all >= 0 need no
  product.
* **Regions.** Bj settles almost every case; the rest go to Bj1x, then K3, then Mix (counts in the certificate).

## Premises and their status

| premise | status |
|---|---|
| Lemma S108 for every length, the (E, F) family | proved by induction (notes/SIMILARITY_LEMMA.md; `verify_premises.py` S108) |
| Bj = beta_j | proof: DOMAIN_LEMMA steps 4-5 with k = j (bracket subtracting n_L [j even]; suffix sum S_j = (n_L + 1)p + q when j and T have different parities, p + (n_L + 1)q otherwise); regression at 525 (sizes, j) |
| Bj1x = beta_{j+1} | proved in v2.7 (DOMAIN_LEMMA) |
| W_i + 1 > beta_i | proved in v2.7 (DOMAIN_LEMMA step 6) |
| K3 = beta_L (odd T) | proof: by Lemma S112, beta_L = n_L X^_L + Z^_L; splitting the sums of X^_L and Z^_L at j gives X_{L-1} = X'(n_j+1)P + [j odd](n_j P + q) + [j even] p and Z^_L = Z'(n_j+1)P + [j even](n_j P + q) + [j odd] p (the odd, resp. even, s > j form the sum p or q by the parity of j); regression |
| K3 <= beta - 1 (even T) | proof: beta - n_L X_{L-1} = G + n_L with G = Z^_{L-1} (Lemma S112); splitting G at j and pr(j+2, L-2) >= 2 (j <= L - 4) gives G + 1 >= 2(n_j+1)(n_{j+1}+1)Z' + 2[j even] n_j (n_{j+1}+1) + 2[j odd] n_{j+1}; regression |
| W* + 1 >= beta_L (odd T), W* + 1 >= beta - 1 (even T) | Lemma S112 and the argument of Proposition S113 (delta - beta <= n_L X_{L-1} <= r + 1 at the largest root r): hand proofs of the paper; delta - beta <= n_L X_{L-1} regression only |
| the last-form coefficients of Lemma S112 | hand proof of the paper (Theorem 25) |
| sided bounds of h_{j-1} | Lemma S68, Proposition S92 step 2: hand proofs of the paper |
| prefix chain X' = X^_j, Z' = Z^_j with S_0, S_1 >= 0 | proved in v2.7 (DOMAIN_LEMMA step 2) |
| theta_{j+1} <= P''/(W - P'' + 2), rho_{j+1} >= (W - P'' + 2)^2 | from Lemma S99 (theta_{j+1} <= (n_{j+2}+1)/(W - n_{j+2}+1)) and n_i + 1 <= P''/2 for the tiers of the word: hand proof (S99) |
| (C1) as the U-part condition | Lemma S78 / Lemma S64 (the support function is exact): hand proofs |

So the computational content of P144 is independent; four groups of hand proofs remain (Lemmas S64/S68/S92 for the
sided bounds, S78, S99, S112 with Theorem 25's last forms). They are shared with P143, P145, P146.
