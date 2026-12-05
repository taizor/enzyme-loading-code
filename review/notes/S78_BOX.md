# S78_BOX: the premises S78-S109 and S99-GENERATORS (v2.18)

Verifier: `verifiers/verify_boxes.py` (letters of `research/TIER_LETTER_DATABASE.json` through `lib/core_d.py`); negative tests
`tests/test_boxes.py` (9 cases). Every statement holds for every length; the finite checks are per letter (37 single-variable
middle letters, 11 first letters with a nonzero level-1 row) or symbolic in free variables.

## 1. Level-1 dynamics and the decoupled criterion (STRUCT)

A single-variable prefix has the level-1 row (f, y | c, D | p, Q). First letters give f in {0, 1} and never both a K and a
P part; their K part is (0, 1, 0) (u_K) or (1, (W, 0) + y), their P part (0, 0, 1) (u_P) or (1, y_1, W + y_2). Every middle
letter (g, (a, b)) keeps f and maps y to g y + (a, b); C0 maps (c, D) to (-c, (W - g) D - c (a, b)) and P likewise; C1 sets
K = f (1, (W, 0) + y'), P = 0; FC sets P = f (1, y'_1, W + y'_2), K = 0; X and u_T clear both. So K and P are never both
nonzero, and the value of a tail r is f (s_f + s_U.y) + (c s_c + s_K.D) + (P part): (C1) with h the support function of the
U ratios, (C2) on the K parts and (C3) on the P parts suffice. This is the premise "(C1) as the U-part condition".

## 2. Lemma S78 with a rational theta (UBOUND, KBOX)

U ratios: |y|_inf <= 2 Pi_{t+1} - 2 after tier t (first letters |y| <= 2 n_0; step |g| (2 Pi - 2) + |a_i| <= 2 (n + 1) Pi - 2
for every letter). At the cut j - 1 with Pi = Pi_j and W + 1 >= 8 Pi, the K part is 0, or (0, lambda, 0) with lambda > 0, or
|c| = 1 with D_1 >= W - 2 Pi + 2 (>= W/3) and |D_2| <= theta D_1, where

    theta = (1 + rho_0) W^2/(W^2 - 6 (Pi - 1)) - 1,   rho_0 = (2 Pi - 2)/(W - 2 Pi + 2).

Entry: D = (W, 0) + y with the U bound, so D_1 >= W - 2 Pi + 2 and rho = |D_2|/D_1 <= rho_0. Step (C0 letters:
|a|, |b| <= n, g <= n - 1): D_1' >= (W - n + 1) D_1 - n >= D_1, and with A = (W - g) D_1 >= (W - n + 1) W/3,
1 + rho' <= (1 + rho) A/(A - n) <= (1 + rho)(1 + x), x = 6 n/W^2 (because 6 A >= W^2 + 6 n). Over the carrier tiers
i (tiers s + 1, ..., j - 1 after the entry tier s): x_i = 6 n_i/W^2 >= 0 and sum x_i <= 6 (Pi - 1)/W^2 < 1, since
Pi = prod_{i < j}(n_i + 1) >= 1 + sum n_i and W^2 > 6 (Pi - 1) for W + 1 >= 8 Pi. For 0 <= x_i and sum x_i < 1,
prod (1 + x_i) <= prod 1/(1 - x_i) <= 1/(1 - sum x_i) (the second by prod (1 - x_i) >= 1 - sum x_i, induction). Hence
1 + theta <= (1 + rho_0) W^2/(W^2 - 6 (Pi - 1)), the rational theta above, derived directly. It is not compared with the
exponential form exp(6 Pi/W^2) of the paper (it is not always larger: at Pi = 2, W = 15 it is smaller); the manuscript
will state the rational bound with this derivation (REVISION_MAP.tsv). The P part is the mirror.

## 3. Box constants and regions (CONST, REGIONS)

For W + 1 >= 8 Pi: gamma = 1/(W - 2 Pi + 2) <= 2/W and theta <= 3 Pi/W (the tests of Proposition S109 and of P143-P146);
with X >= Pi: gamma <= 1/(W + 1 - 2X) and theta <= 2X/(W + 1 - 2X) (the box of Lemma S125 in verify_transport.py).
From W* + 1 > beta_j (S113-WSTAR), beta_j >= n_j P (Pi_j (c + 2) + d_j c) and Pi_j <= X_{j-1} <= 2 Pi_j - 1:
W + 1 >= (n_L + 1) P n_j X_{j-1} (so Pi_j <= (W + 1)/QQ and W + 1 >= 4 (n_L + 1) P n_j when X_{j-1} >= 4), and for j = 1
W + 1 >= P n_1 (3 n_L + 4) (n_0 = 1), P n_1 (4 n_L + 6) (n_0 = 2); W + 1 >= 8 Pi_j for j <= L - 3 (P >= 4).

## 4. The generator list of Lemma S99 (GEN)

On level 2 every middle letter acts on the dead parts KU and PU by D_{g,(a,b)}: (lambda, rho) -> (lambda + rho (b, -a), g rho),
on the KP part by the C0 map (zero for other letters), and moves the KP part into KU through FC (rho (zeta_1 + b + W,
zeta_2 - a, g)) and into PU through C1 (rho (-zeta_1 - b, -zeta_2 + a + W, -g)); no other block is nonzero. D maps compose
as similarities. By induction from the right, every right vector at the cut j is D_{G,V} c (column without KP part),
D_{G,V} c_dead + rho (zeta, 1) (all-C0 word), or D_1 (D_l D_2 c_dead + rho_s e_l(zeta)) (top non-C0 letter l on tier s);
each is affine in (G, V), zeta and rho separately, so hull vertices and box corners suffice, and rho = rho_bar c_kp + excess
(Lemma S99 item 1) splits into (c)/(d) plus (a)/(e). This is the list (a)-(e).

## 5. Status

S78-S109 and S99-GENERATORS are closed (ledger analytic entry S78_S99_premises). The ROW-SPECIFIC item of P145_c2
(the generator formula of Lemma S99 (d)) follows from GEN. Lemma S101 (51 scalar conditions) is not used by the rows as a
premise: the transport verifier re-derives its bounds for Lemma S125.
