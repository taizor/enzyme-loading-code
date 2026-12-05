# S135_CHAIN: the logical connection of Proposition S134 and Corollary S135 (v2.19 audit)

Words that rise once, at a tier 1 <= j <= L - 3: value = v . R_j . r, with v the level-1 vector of the single-variable prefix
on tiers 0..j-1, R_j the two-variable rise letter, r the level-2 right vector of the suffix on tiers j+1..L-1 and the last
letter. Each step and what checks it (verifier obligation ids; rows in brackets):

1. r is a nonnegative combination of the generators (a)-(e) of Lemma S99: BOX-GEN (letter blocks, composition of
   similarities, affine dependence), PREM-S99 (item 1: zeta box, rho >= rho_bar c_kp).
2. Core = generators whose suffix similarity is an alternating carrier word; pure carrier words are convex combinations
   of core generators (Lemma S126: PREM-S126).
3. Every non-core generator lies in cone(core) + box slack (inclusion (B), the block inequality): kinds (b), (c)
   [C157_b4, C157_btop, C157_cb3, C157_cb12, C157_cpre, C157_charts], (e) [C157_e], (d) [C157_d2, C157_d1, C157_d1bnb,
   C157_cover, P156x], with the transport intervals TR-S127, TR-S128, TR-S130, TR-S133, TR-BASE, TR-KAPPA, TR-PROPAGATE
   [L149, L150, L152] and the domains W* + 1 >= beta_i (S113-WSTAR, S134_domains).
4. The box slack is nonnegative against l = v R_j: the leads of l are >= 0 and its ratios lie in the boxes of Lemma S125
   (TR-S125 [L147]: lead >= sum lambda_g lead_g with lambda_g >= 0 and the ratio bounds), the level-1 leads of v are >= 0
   and its K/P ratios are in the box of Lemma S78 (BOX-STRUCT, BOX-K, BOX-CONST).
5. Each core tail t = R_j g is nonnegative against every single-variable prefix: the decoupled criterion (C1)-(C3)
   suffices (BOX-STRUCT) and holds for the core and the enlarged core [P143, P144, P144_dom, P145_par, P145_c2, P145,
   P146a_par, P146a, P146b_c2, P146b_top, P146b_j1] with the boxes and regions of Proposition S109 (BOX-K, BOX-CONST,
   BOX-REGIONS) and the support function of the U ratios (PREM-S64, PREM-SIDED).
6. Hence v R_j r = sum lambda_core (v . t_core) + l . slack >= 0 with lambda >= 0: Corollary S135 and the class of words
   rising once at 1 <= j <= L - 3.

The connection is linear: steps 1, 3 and 5 are cone statements and step 4 makes the slack nonnegative on the same left
vectors that step 5 uses for the core. No step uses an unverified premise; the ledger lists the obligations of steps 1-5
under the analytic entry S135_chain. S134-COMPLETE (kind (d): step 3 for kind (d)) and S135-COMPLETE (steps 1-6).
