# The first family of the class rising at L - 1 (v2.28)

Verifier `verifiers/verify_firstfam.py`, library `lib/firstfam.py` (with lib/vertex.py), certificates
`certificates/firstfam_cert.json.gz` (search `explore/v228/first_cert.py`), map `review/out/t106_map.json`, negative tests
`tests/test_firstfam.py`. Ledger ids FF-CLASS, FF-DOM, FF-MAP, FF-CERT.

## T106: the map

The products rise generator x last generator with the kinds of the first family (rise C0 + C1 with last C0 + FC, and the
mirror) give 240 distinct nonzero tails (the paper's count), with 240 distinct U parts. 216 of them have a U part
certified for (C1) by S88-UCERT, and their K and P rows are among the 1,178 rows of S88-KP: these tails are
nonnegative against every single-variable prefix by the argument of Theorem S84 (direct). The other 24 have a U part
for which (C1) is false (exact witnesses, S88-UOPEN); they are proved here with the K/P compensation.

Relation to the paper's list (204 direct, 10 canonical multiples (S71, S72), 18 by Theorem S85, 2 + 4 by S77, S86,
2 by S87): our direct set is larger (216 against 204) because the 8-piece bound of h_{L-2} certifies (C1) for 12 tails
the paper treats through S71/S85; the remaining 24 are all of the paper's compensated kinds. The paper does not list its
tails by name, so the correspondence is by count and by kind, not tail by tail; every one of the 240 tails is proved here.

## The argument for the 24 tails

Prefixes are classified by the top non-carrier letter (FF-CLASS, from the database: C0 carries K and P, C1 enters K and
kills P, FC enters P and kills K, X and uT kill both; first letters: 3 dead, 6 alive, u_K and u_P with f = 0).

* K-alive: value >= s_f - h_{L-2}(-s_U) + E_K - |s_c| (S88-KTERM; E_K = k_1 (W - m - 1) - |k_2| (m + 1), m = 2 Pi_{L-2} - 2),
  with h_{L-2} bounded by the 8 pieces (PREM-SIDED, U-DIAG). P-alive: mirrored row (p, q_2, q_1).
* Dead: the value is s_f + s_U.y over the dead words. The chain bound of lib/vertex.py with the stop letters X, uT and the
  dead first points at tau = 0. The carriers of ratio -1 and n - 1 are dominated (FF-DOM): the dead support satisfies
  G_{t-1}(+-d) >= n (|d_1| + |d_2|) (constant X letters, dead first points), so a ratio -1 carrier is at most the chain
  carrier on the same side, and a ratio n - 1 carrier at most the X letter of ratio n with the same offset (G <= h).
  The dead inequalities are tight: the canonical dead words have value Q_i(W) (Theorem S71), so the constraints include
  Q_0 and Q_{L-2} of Theorem 25 (delta_0 = (2 n_0 + 1) Pi (a + 1)(b + 1) - 1, delta_{L-2} = (2 a Pi' + 1)(b + 1) - 1,
  cross-checked with lib/domains.rule), besides Q_tau, Q_{L-1}, Q_L and, at even T, the extra form.
* u_K, u_P (f = 0): Lambda k_1 >= 0, Lambda q_2 >= 0 (S88-KP).

## Consequences for the old obligations

The statements used by the proof of Theorem S88 from Theorems S71, S85 and Propositions S77, S86, S87 (that the listed
tails are nonnegative against every single-variable prefix) follow from FF-CERT and S88-UCERT for every first-family tail;
the paper's sufficient conditions ((X), (E), the 23 conditions of S86, the coefficient tests of S87) are not re-checked.
