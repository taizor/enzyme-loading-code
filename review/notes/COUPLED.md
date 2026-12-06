# COUPLED: the 48 coupled tails of the class rising at L - 2 (P113_bad, Proposition S92), v2.22

Verifier `verifiers/verify_coupled.py`, certificates `certificates/coupled_cert.json.gz` (LP search:
`explore/v222/coupled_cert.py`, `dead_cert.py`, `merge_cert.py`; the LP is only a search, every multiplier is checked exactly),
negative tests `tests/test_coupled.py`. Notation as in notes/U_PARTS.md (cut T = L - 3, region variables, z = W + 1).

## 1. Coverage (COUPLED-COVERAGE)
Enumerating all 85,440 products (rise generator x single letter x last generator, database) without deduplication: the tails
whose U part is one of the 48 coupled U parts of v2.21.3 are exactly 48 tails, one generation path each (no U part is shared
by two different tails, so nothing is lost by the deduplication of verify_uparts.py). They are mirror closed (24 pairs under
(f, u_1, u_2, K, P) -> (f, u_2, u_1, mirror P, mirror K)), the single letter is C0:10/00 or C0:10/01, both K and P rows are
nonzero, both components of s_U are >= 0 on the region. The 48 witnesses F < 0 of U-COUPLED concern (C1) alone; the values of
the full tails are nonnegative (below).

## 2. Classification of the prefixes (CPL-CLASS)
A single-variable prefix on tiers 0..T is classified by its top non-carrier letter (the carriers are the C0 letters):
C1, or a first letter with K part (1, (W, 0) + y): K-alive; FC, or a first letter with P part (1, y_1, W + y_2): P-alive;
X or uT, or a first letter with f = 1 and no K, P part: dead; the first letters u_K, u_P (f = 0) with carriers only: value
Lambda k_1 or Lambda q_2 (>= 0 since the leads are >= 0). The database has no other first or middle letter.

## 3. Alive words (P113_bad, CPL-KTERM, CPL-ALIVE)
The carriers act on the tail K row by (s_c, s_K) -> (-s_c - v.s_K, (W - g) s_K) (C0 block), with g <= n - 1 and |v_i| <= n.
Going down from the cut to the entry tier, s_K becomes Lambda s_K (Lambda = prod (W - g_j) >= 1) and
|s_c| grows by at most (k_1 + |k_2|) sum_j n_j prod_{i > j} (W - g_i) <= Lambda (k_1 + |k_2|) sum_j n_j/(W - n_j + 1)
<= Lambda (k_1 + |k_2|), since sum n_j <= Pi' - 1 and W >= 2 Pi' - 3 on the region. At the entry the K part is
(1, (W, 0) + y_t) with |y_t| <= m = 2 Pi' - 2 (BOX-UBOUND), so the K term is >= Lambda E_K - |s_c| >= E_K - |s_c| when
k_1 >= 0 and E_K = k_1 (W - m - 1) - |k_2| (m + 1) >= 0. With s_U.y >= -h_T(-s_U) (8 pieces of U-PIECES):
value >= s_f - h_T(-s_U) + E_K - |s_c|. The P row is the mirror (p, q_2, q_1). In region variables m = 2 Pi' - 2 exactly
(no need of the weaker bound 2 (z - b c)/(kappa (a + 1)) - 2). All 48 tails, K and P rows, both parities: certificates on the base
domain.

## 4. Dead words (Proposition S92; DEAD-BELLMAN, CPL-REGION, CPL-DEAD)
Lemma DEAD-BELLMAN (upper bound, not optimality). For w = (u_1, u_2) >= 0, M = max, m = min, the support function G_t of the U
ratios of the dead words satisfies G_t(-w) <= max over tau <= t of
C_tau = Lambda_tau S_tau + E_same M - E_other m, Lambda_tau = pr(tau + 1, t), E_same / E_other the sums n_s pr(s + 1, t) over
the tiers tau < s <= t of the parity of t / of the other parity, S_0 = n_0 (M - m), S_tau = n_tau max(h_{tau-1}(w) + M,
h_{tau-1}(-w) - m). Proof (each step checked symbolically on the database tables): the dead first letters (0, 0), (n, -n),
(-n, n) give G_0(+-w) = n_0 (M - m); the seven X letters (uT acts as X:00/00 on level 1) are below the stop; the carrier of
ratio -(n + 1) continues the chain (+M for -w, -m for +w, alternating); ratio n - 1 is below the stop because dead words are
words (G <= h, h >= 0); ratio -1 is below the chain since G >= 0 and G_{t-1}(-w) >= S_{t-1} >= M for t >= 2, and below the
stop at t = 1 (G_0(-w) = n_0 (M - m), h_0(w) >= (n_0 + 1) M - n_0 m). The stop is bounded with the same-sign bounds
h_{tau-1}(+-w) <= (M - m) X_side + m (Pi_{tau-1} - 1) (PREM-SIDED, U-DIAG).
The simpler bound (X_T - 1 - [T odd]) M (the numerical dead lemma behind code/ksp_bad_sym.py; not used here) is too weak: at realizable points with W at W* it fails by up to 24 % of s_f while the exact value has a margin >= 8 %;
the chain bound is essentially exact there.

Region by the stop tier. tau = 0: the region of lib/uparts.py. tau >= 1: variables A, B, C, N0, R0, R1 (parity sums of tiers
1..tau-1), V (n_tau = 1 + V), E1, E2 (segment sums), w; S0, S1, Pi_{1..T} of the cut by grouping; the rule form
beta_tau = n_tau ((Pi_{tau-1} - d_tau) Lambda (a+1)(b+1)(c+2) + 2 d_tau Lambda (a+1)(b+1)(c+1)) + (a+1)(b+1)((c+1) E1 + E2)
+ a (b+1) + b (c+1), d_tau = R0 + [tau odd], delta_tau = (2 n_tau Pi_{tau-1} + 1) Lambda (a+1)(b+1) - 1; the constraints are
those of the cut plus Q_tau >= 0 and z >= beta_tau (Theorem 25, S113-WSTAR). The certificates cover both parities of T and of
tau, both stop branches and both orders of u_1, u_2, for the 48 U parts, on the base domain.

This replaces the route of the paper (Steps 2 and 3 of Proposition S92: 6 symmetric identities P114_sym and 42 cone
certificates P114_cone) by a direct certificate for each of the 48 U parts; the cone lemma is not needed.

## 5. S90-S92 (ledger analytic entry S90_S92_chain)
Every tail of the class rising at L - 2 is (rise generator)(single letter)(last generator) up to nonnegative combinations
(85,440 nonzero products, all enumerated). Against a single-variable prefix on tiers 0..T its value is
f (s_f + s_U.y) + (K term) + (P term), with K and P never both nonzero (BOX-STRUCT). Then:
- U part zero: the value is the K or P term, >= 0 by (C2)/(C3) (R2-KP, all 46,420 rows).
- U part not coupled (35,457 U parts): (C1) (U-CERT) with (C2)/(C3) (R2-KP): decoupled criterion.
- U part coupled (48 U parts, exactly 48 tails, CPL-COVERAGE): by CPL-CLASS the prefix is K-alive, P-alive, dead or a u_K/u_P
  word; CPL-ALIVE, CPL-DEAD and the leads k_1, q_2 >= 0 cover the four cases.
S89 (region conditions) and S90 (the identity at even T) are R2-S89 and R2-S90. No admissible prefix is left unclassified.
