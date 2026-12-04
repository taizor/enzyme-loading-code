# P146a_par, P146a, P146b_c2, P146b_top, P146b_j1 / Proposition S124 (v2.12)

Status: the five rows are verified independently of `code/` (verifiers `verify_core_a1.py`, `verify_core_b23.py`,
`verify_core_bt1.py`, `verify_core_bj1.py`, `verify_premises.py` TOP2 and SHORT), from the letter database. Premises at
the end.

## 1. (a) j = L - 4: P146a_par and P146a

**Parametrization (P146a_par), every size.** Below the letter on tier L - 1, S1 has exactly two tiers: a carrier on tier
j + 1 (size n_{j+1}) below the word w of one tier j + 2. Lemma S108 for k = 1 gives p_w = n_{j+2}, q_w = 0, so
e1 = q_w = 0 and P1'' = P_w = n_{j+2} + 1; then P1 = (n_{j+1} + 1)(n_{j+2} + 1), p1 = n_{j+1}(n_{j+2} + 1), q1 = n_{j+2},
and the whole word (P, p) follows as in notes/TOP_PARAMETRIZATION.md section 2. Checked as a symbolic identity (two
carriers composed in both phases) in `verify_premises.py` TOP2; this replaces the check at 8,000 random similarities
(`ksp_t1b2_parcheck.py`). The region class is `lib/c1t.RegionTop(lower=2)` (P1'' = 2 + F, e1 = 0).

**Parity classes.** T = L + 1 = j + 5, so j and T have different parity: the classes (odd, even) and (even, odd), and
only these (checked in SETUP).

**(C2), (C3): no new computation.** The tails are those of P145 (`lib/core_t.tails_t`: the generator depends on S1 only
through its similarity), and the (C2) family of P145_c2 (`lib/core_t.domain_top`) has S1 = (n2 + 1)(n3 + 1)(1 + M) with
M >= 0 and p in [plo, phi]. At M = 0 the two-tier similarity is the vertex p = plo = n_{j+1}(n_{j+2} + 1) (symbolic check in
TOP2, all three regions); the regions and box constants of Proposition S109 depend only on n_j, P, n_L and the prefix. So
every (C2) case of P146a is a case of P145_c2 (verified in v2.11), and (C3) follows by the same mirror.

**(C1).** 9,960 mirror representatives x 2 similarities x 2 classes = 39,840 cases (the archived baseline, with the mirror
used once). Cascade Bj, BL1x; certificate `certificates/core_a1.json`: (odd, even) Bj 19,605, BL1x 315; (even, odd) Bj
19,524, BL1x 396; no failure (search 668 s, verification 676 s).

## 2. (b) j = L - 3: the suffix has exactly two tiers

Everything is explicit (`lib/short.py`): tiers j + 1 (n1) and L - 1 = j + 2 (nm).

* **Similarities.** A word of one tier is one carrier: (-(n + 1), -n, 0) and (-(n + 1), 0, -n) (Lemma S108, k = 1; checked
  against the carrier blocks). No similarity hull is needed.
* **Box values** (notes/S99_BOX.md, proved for every length): top family theta_{L-1} = (n_L + 1)/(W - n_L + 1), no rho;
  tier-(j + 1) family theta_{j+1} = ((n_L + 1) + nm (W - n_L + 1))/((W - n_L + 1)(W - nm + 1)) and R1 = rho/c_kp >=
  rho_bar = W - nm + 1. Denominators: W >= n_L and W >= nm hold on every region (region facts). n = 1 is included: every
  variable is n - 1 >= 0. The normalization: the generators carry R1 c_kp (Lemma S99), so the lower bound is on R1.
* **The exact test.** e = A + B theta + (C + D theta) R1 >= 0 for theta = hn/hd and every R1 >= rho_bar iff
  E1 = hd C + hn D >= 0 and E0 = hd (A + C rho_bar) + hn (B + D rho_bar) >= 0. Both are linear in e with coefficients free
  of theta and R1, so the sided bounds and the case analysis of lib/c1.Region are applied to (E0, E1) directly.
* **Regions** (C1): Bj = beta_j, Bj1x = beta_{j+1}, BL1x = beta_{L-1} from the recurrences of notes/DOMAIN_LEMMA.md
  (`lib/short.rule_beta`; DOMAIN_LEMMA covers j <= L - 2 and j <= L - 3); regression against the rule forms at 270 sizes
  (SHORT). The prefix relaxation (Zt, D) of TOP_PARAMETRIZATION section 4 applies unchanged.
* **Parity classes.** T = j + 4: (odd, odd) and (even, even).

**P146b_c2.** Both families, three regions (Proposition S109 box constants), 12,096 K rows each, 2 similarities x 4
signs: 2 x 3 x 12,096 x 8 = 580,608 cases (the archived baseline); (C3) by the mirror (P rows = mirror images, checked).
The tier-(j + 1) generators are checked against the letter blocks (Lemma S99 (d)).

**Results.** P146b_c2: 580,608 cases, no failure (606 s). P146b_top: (C1) on the 9,960 representatives of the top
family (the U parts of P145), 39,840 cases: (odd, odd) Bj 19,548, BL1x 372; (even, even) Bj 19,314, Bj1x 132, BL1x 474
(search 314 s, verification 232 s). P146b_j1: (C1) on the 9,876 representatives (19,752 U parts) of the twelve-letter
tier-(j + 1) family, 39,504 cases: (odd, odd) Bj 19,380, Bj1x 372; (even, even) Bj 19,146, Bj1x 606 (search 1,361 s,
verification 1,049 s; the archive estimated 25 h). These Bj counts match the archive (186 and 303 U parts, i.e. 372 and 606
cases), and Bj1x closes all of them, as there.

**A structural observation.** The number of cases that Bj leaves is the same for P145, P146a and P146b_top in each class
((odd, odd) 372, (odd, even) 315, (even, odd) 396, (even, even) 606), and P146b_j1 has 372 and 606 as well: the Bj deficit
is a property of the U part (its negative monomials all carry the size of the letter's tier, notes/P145_CORE_T1.md), not of
the length of the lower word.
The archive split this run into 29 parts (`ksp_dk2_chunks.sh`, 16 chunks in checks.tsv); here every case is identified
by (U-part index in the sorted list, similarity) and the certificate lists exactly the non-Bj cases; the verifier checks
that the cases are exactly 2 x 9,876 per class, each once.

## 3. Premises

| premise | status |
|---|---|
| Lemma S108 (k = 1, 2 and every length) | proved (SIMILARITY_LEMMA, TOP2) |
| Lemma S99 item 1 (theta, rho bounds) | proved for every length (notes/S99_BOX.md) |
| Lemma S99 items 2-3 (dead parts, exits) | Lemma S62 blocks, checked for every letter |
| Lemma S99: the generator list (a)-(d) | hand proof of the paper |
| regions = rule forms; W_i + 1 > beta_i | proved (DOMAIN_LEMMA) |
| W* + 1 >= beta_i for the forms used (Theorem 25 / Proposition S113) | hand proof (largest root over the forms) |
| sided bounds of h_{j-1} (Lemmas S64, S68, Proposition S92 step 2) | hand proofs of the paper |
| Lemma S78 and the box constants of Proposition S109 | hand proofs of the paper |
| prefix relaxation (Zt, D) | proved (containment) |
