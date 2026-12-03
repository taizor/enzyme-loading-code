# Lemma S126 (a polytope for the similarities) for every size (v2.11, Priority B)

Status: analytic proof; the per-letter steps are checked symbolically for every n >= 1 and P >= 1 in `verify_premises.py`
(section S126). The paper checks the per-letter inequality for n <= 39 and P <= 59 and notes that it is linear in P; this
replaces that finite check.

**Per-letter steps** (letters from `research/TIER_LETTER_DATABASE.json`, Lemma S61: a letter acts on U ratios as
y -> g y + v, v = (a, b)). For each of the 36 single-variable letters (the 24 off-diagonal letters of the lemma and the 12
diagonal ones), the signs of g, a, b are fixed for integers n >= 1 (their coefficients in n - 1 have one sign), and:

1. |g| (2P - 1) + |v|_1 <= 2P(n + 1) - 1 for all n, P >= 1 (a polynomial in (n - 1, P - 1) with coefficients >= 0).
   Equality holds for the carriers (|g| = n + 1, |v|_1 = n).
2. Every letter other than the two carriers C0:10/00, C0:10/01 has |g| <= n; every C0 letter other than the carriers has
   |g| <= n + 1 - min(2, n) (|g| <= 1 at n = 1, |g| <= n - 1 for n >= 2).
3. Both carriers map V -> -(n + 1) V + v with v in {(0, -n), (-n, 0)}, so V1 + V2 changes in the same way.

**Proof of the lemma from the steps.** l1 bound: by induction over the letters, |G| + |V|_1 <= 2P - 1 is preserved, since
a letter maps (G, V) to (gG, gV + v), and |gG| + |gV + v|_1 <= |g|(2P - 1) + |v|_1 <= 2P(n + 1) - 1 by step 1, with P
replaced by P(n + 1). |G| bound: |G| = prod |g_i|; a word with a non-carrier letter on tier i has |g_i| <= n_i (step 2), so
|G| <= P n_i/(n_i + 1) = P - P/(n_i + 1) <= P - m; for C0 words, |G| <= P - min(2, n_i) P/(n_i + 1) <= P - m'. Such a word
lies in Q(P - m) (resp. Q(P - m')). Carrier-only words: G = (-1)^k P, V1 + V2 is the same for all of them (step 3), and the
extremes obey max V1' = -(n + 1) min V1 and min V1' = -(n + 1) max V1 - n, so they are attained by the two alternating
words, whose similarities are a0 and a1; every carrier-only V lies on the segment [a0, a1]. QED
