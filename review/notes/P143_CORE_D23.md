# P143 / Proposition S121: (C2) and (C3) for the four-letter kind (d) (v2.9)

Status: independently verified (`verify_core_d23.py`, certificate `certificates/core_d23.json`), from the letter database
of v2.8; nothing under `code/` is used. Premises that remain hand proofs of the paper are listed at the end.

## What is tested

A *kind-(d) core tail* is t = R_j g with R_j a rise letter on tier j (a two-column middle generator, 144 letters) and g a
generator of kind (d) of Lemma S99: for a level-2 column c of a last generator with a nonzero dead part and a nonzero KP part
(10 of the 33 level-2 columns), a letter l on tier j + 1 among the **four letters**, and the alternating carrier word on tiers
j + 2, ..., L - 1 (at least two tiers, similarity (G, V)):

    g = M_l ( D_{G,V} c_dead + rho c_kp (zeta, 1) ),   zeta at the corners (+-theta, +-theta) of the KP box (exits only),

with M_l the level-2 block of l (checked against the closed formula of Lemma S99 (d), which is used to build g). The four
letters are exactly the non-C0 single-variable letters with g = -n and an offset coordinate -n: X with offsets (-n, 0) and
(0, -n), C1 with (1, -n), FC with (-n, 1) (the text of Propositions S121 and S122 said "the four letters above" without
listing them; corrected in the manuscript, v2.9). Result: 100 generators, 12,960 nonzero tails, 3,384 distinct K rows
(c, d1, d2) and 3,384 distinct P rows - the archived counts.

For each K row, each of the 8 similarities of Lemma S108 (G = sigma P'', V = (sigma p, -sigma q) in either order,
p at its two bounds) and each of the 4 sign choices, (C2) is the polynomial inequality

    coef0 d1 - s1 coef1 c - s2 coef2 d2 = A + B theta + C rho + D theta rho >= 0,  0 <= theta <= (n2 + 1)/(W - n2 + 1),  rho >= RBm,

in three regions (Proposition S109): gen (X_{j-1} >= 4; W + 1 >= 4 (n_L + 1) P n_j; coef = (W QQ, 2 QQ, 3 (W + 1)),
QQ = (n_L + 1) P n_j), j1n1 (n_0 = 1; W + 1 >= P n_j (3 n_L + 4); coef = (W, 2, 6)), j1n2 (n_0 = 2;
W + 1 >= P n_j (4 n_L + 6); coef = (W, 2, 9)), in the variables A, N1, N2, N3, C, M, w >= 0.

## Compression

* **Mirror (3A).** The P rows are exactly the images of the K rows under Lemma S72 ((p, q1, q2) -> (p, q2, q1) with
  V1 <-> V2), checked as an equality of polynomial sets, and the 8 similarities are closed under V1 <-> V2; the regions do
  not involve V. So (C3) on the P rows is (C2) on the K rows, case by case: 649,728 cases become 324,864.
* **Bilinear strip lemma (3B, `lib/bilinear.py`).** F = A + B theta + C rho + D theta rho >= 0 on 0 <= theta <= h,
  rho >= r >= 0 iff C >= 0, C + D h >= 0, A + C r >= 0, A + B h + (C + D h) r >= 0; a smaller certified lower bound for rho
  may replace r. The archived test (early exit, then lower bounds 1, Dn, RBm) is this lemma. **Finding:** every one of the
  324,864 cases passes with r = 0, so (C2) and (C3) hold for every rho >= 0: the lower bound of rho is not needed.
* **Polynomial reuse (3C).** Each row entry is affine in (G, V1, V2) and in theta, rho separately (checked); its 35,514
  parts reduce to 1,128 distinct polynomials in (a, c, W, m), each composed once into the region variables. The 4 sign
  choices share all products; only additions differ. Common positive factors (R1 (W + c + 1), W + 1, ...) occur in about a
  third of the rows; they were not removed (not needed for speed).

## Premises (hand proofs of the paper, not re-proved here)

Lemma S78 and the box constants of the proof of Proposition S109 (they give the three test polynomials); Lemma S99 items
1-3 (the KP part at cut j + 1 is rho (zeta, 1) with |zeta| <= theta_{j+1} and rho >= the product bound; theta_{j+1} <=
(n2 + 1)/(W - n2 + 1) because every theta_t <= 1); Lemma S108 for every length (checked here for 2, 3, 4 tiers); Lemma S126
(the alternating words are the core). Checked here exactly: Lemmas S61 and S62 for all single-variable letters, the
composition rule of Lemma S93, the kind-(d) generator formula, the region facts 1 <= Dn <= RBm and plo <= phi.
Proposition S122 ((C1) for the same tails), P144 itself, Proposition S59 and the other classes of Section S3 are separate
obligations.
