# The bounce class: Lemma S95, Propositions S96, S97 (v2.27)

Verifier: `verifiers/verify_bounce.py` (quick, sympy; no code from `code/`). Negative tests: `tests/test_bounce.py`
(17 damages, all rejected; one earlier damage, "KP carrier at W >= 2n", was a true stronger claim and was replaced).
Ledger ids: S94-EMPTY, S95-IDS, S96-FL, S96-SUPPORT, S96-FIRST, S97-CHAIN, S97-FR. Obligations: L117 (S95), P118 (S96),
P119 (S97).

## What is checked

* S94 / S95 (d): the database has exactly one empty letter between the levels, the 0/1 map of the leads
  (KU.kt, KU.pt, PU.kt, PU.pt) onto the block (K.d1, K.d2, P.q1, P.q2).
* S95 (a): each of the 144 rise generators maps the block to the leads by s I, s in {0, W+1, W+n+1, W-n+1}.
  (b) each single-variable letter (28 distinct letters, 37 names) maps the block rows of level 1 into the block by a
  scalar s >= 0 (W >= 3n) and has no other entries there. (c) unit columns at the leads at level 2.
* S96 (F_L), U terms: for the 42 distinct lead tuples, every lead minus or plus its partner lead is C + u.y with
  C - max(|u_1|, |u_2|)(2 Pi - 1) >= 0 at W = 6 n Pi - 2 + w, n = 1 + p, Pi = 2 + P (168 conditions). The bound on y:
  ||y||_1 = max over the four diagonals of u.y, every letter maps y -> g y + (a, b) with |g| <= n + 1 and
  |g| + |a| + |b| <= 2n + 1 (checked on the U block of every letter), so m' + 1 <= (n + 1)(m + 1); the 7 closed and 72
  open starts into level 1 have ||y||_1 <= 2 n_0 + 1 (open: W >= 4 n_0). Hence ||y||_1 <= 2 Pi - 1 at the cut j - 1.
  This replaces the paper's appeal to the S64 support recursion by a direct check of the same inequality.
* S96, K and P terms: alpha D + gamma c with the same alpha >= 2n + 1 (W >= 3n) and |gamma_0| + |gamma_1| <= 2n + 1;
  every letter kills the K row, replaces it by an entry (c = f, D = y' + W f e_1, so e = D_1 - |D_2| >= W - (2 Pi - 1)
  >= 1), or is a carrier (c -> -c, D -> (W - g) D + c o with (W - g) - |o_1| - |o_2| >= 1 for W >= 3n); P mirrored.
  Closed starts have D = y + W e_1 or c = 0, D = (lambda, 0); open starts have c = f and e >= f (W >= 4 n_0).
  W >= 6 n Pi - 2 >= 3 n_s on earlier tiers. beta_j >= 3 n_j Pi M_j (S137-RULE) is cross-checked against
  lib/domains.rule on 300 random paths.
* S96, first letters at level 2: the 23 closed two-variable first generators and the 106 open three-variable starts
  have dominated leads for W >= 2n - 1.
* S97 (F_R): for each rise generator, s = +-1 and the K or P inequality, psi has no row of the other law, its main row
  is A (1, -s, z_0) with A >= 0 and |A z_0| <= (2n + 1) A, and its KP row has kp >= |kt|, |pt| (W >= 3 n_j).
  Through every level-2 letter (148 letter x law x sign cases): the leads are kept, z -> g z + c_0 with |g| <= n + 1,
  |g| + |c_0| <= 2n + 1 (so |z| <= (2 n_j + 2) M - 1), the other law row stays zero, the KP row is killed (76), replaced
  by A-leads with kp = A (W +- z') (36) or kept by a carrier with kp -> k' k + a.u, k' - |a_1| - |a_2| >= 1 for W >= 3n
  (36). Pairing with the 33 last generators into level 2 at W = n_j M (4 n_L + 5) - 2 + w; the 42 last generators into
  level 1 have dominated blocks for W >= 3 n_L. beta_j >= n_j M (Pi (n_L + 1) + 1), Pi >= 4 for j >= 2, is an identity
  bound of the rule form plus a random cross-check.

## Premises

W* + 1 > beta_j (S113-WSTAR), the rule forms (S137-RULE), W >= 12 n_0 - 1 at tier 0 (S138-STARTS), and Lemma S55
(C3D-CONE): words use nonnegative combinations of the generators, and domination and the identities of S95 (a) pass to
such combinations. The induction on the number of bounces in the proof of Lemma S95 is prose and is not re-checked.

## Results

BOUNCE-COMPLETE: L117, P118, P119 are INDEPENDENT. Closure: INDEPENDENT 84, REPLACED 3, OUTSIDE-S151 3, UNUSED 14,
REQUIRED-OPEN 11 (P103_verify and the old S88 route of 10). Every obligation in the transitive closures of Theorem S98
(38 results) and Theorem S149 (64 results) is INDEPENDENT or audited REPLACED: S149-COMPLETE.
