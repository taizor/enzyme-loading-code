# CHECKPOINT (v2.14: unified transport lemma; exit generators C157_e, C157_d2; W* + 1 >= beta_main for even T)

Baseline v2.13 = 1b976d9, zip 5df6f874..., manifest 3,214 entries: verified (Gate 0). Ledger baseline 30/10/75/1; now 37/10/69/0.

| item | state | where |
|---|---|---|
| transport (L147, L149, L150, L152, P156x) | proved: affine rule + 192 margins; S125 from 219 rise letters (4,286 cases), domain 8 n_j X_{j-1} proved; propagation for every length | lib/transport.py, verifiers/verify_transport.py, notes/TRANSPORT.md |
| C157_e (Proposition S132) | proved: E >= 0 on beta_s in 24 configurations | lib/exitd.py, verifiers/verify_exit.py, notes/C157_D2.md |
| C157_d2 (Proposition S134 exit letters) | proved: column value + x8 E >= 0, 24 configurations x 10 parts (3 infeasible, 8 J1 duplicates) | same |
| W* + 1 >= beta_main (even T) | proved (beta_main > delta_main) | verify_exit.py LASTEVEN |
| C157_d1 (non-exit) | open (see notes/C157_D2.md section 6, 2026-12-05: beta_s alone is not enough, supplement corrected; candidate W* lemma W* + 1 >= (n_L + 1) Z' + 2 (n_j + 1) X_{j-1} numerically, equality cases; tools lib/d1chart.py, lib/d1test.py): 6 of 10 parts close with the shrink S >= (D(X_{s-1} - 1) + [T odd] eps) Q3 + [T even] 2 e3 on beta_s, beta_j, beta_{j+1}, beta_0, last forms, beta_main; parts last-175 K, last-181 K, last-247 U, last-255 U (|x2| = n_L + 1) need finer charts (probe: margins about 0.2 % at paths of ones) | /tmp exploration scripts recorded in notes/C157_D2.md section 6 |
| C157_d1bnb, C157_cover, C157_charts, kinds (b), (c) | not started | next version |
| premises | open: S78-S109, S99-GENERATORS, ROW-SPECIFIC (P145_c2, P146b_c2) | PREMISE_IDS.tsv |
| S151 map | 32 dependency lines, 31 unique open obligation ids | S151_MAP.tsv |

Restart: `python3 review/verify.py --certificates --mode incremental`, `python3 review/ledger.py`, `python3 review/s151_map.py`,
tests test_transport, test_exit, test_ledger, test_runner. Next: C157_d1 charts (largest prefix tier h, all-ones prefixes),
then the coverage of the kind (d) splits, kinds (b) and (c) with lib/transport.py, S135.

## v2.15 in progress (2026-12-05)

- DOMAIN-CORRECTION: verify_exit.py DOMAIN (exact enumeration, sizes (1, 3, 1, 1, 1, 1), j = 2, s = 3: negative at
  W + 1 = beta_s = 112, positive at beta_1 = 180); ledger ANALYTIC entry S134_domains; test_exit DOMAIN damage rejected.
- verify_charts.py: segment cone lemma (tiers <= m), ones families, prefix invariants (notes/CHARTS.md).
- Threshold lemma (notes/C157_D2.md section 7): at n_L = 1 the form at h (first largest tier of 0..j) when n_h >= n_s, else
  beta_s, dominates R (no failure in 241,955 cases); for n_L >= 2 the last form is needed in some cases and no single form
  works on the region n_L >= n_x: the proof needs two-form certificates. Every quantity is affine in each segment and in
  n_j, n_s, n_L, so charts with exact vertices (notes/CHARTS.md) apply.
- Next: (1) charts for the threshold lemma (h exposed; R1, R2 bounded by n_h; middle and S2 free) with the rule above and
  two-form certificates for n_L >= 2; (2) the d1 value V on the same charts (not affine: homogenized simplex charts);
  (3) coverage. Commit messages: /tmp/cmsg25.txt next.
- 2026-12-05 later: THRESHOLD-BOUND proved (notes/WLEMMA.md, verify_wlemma.py: 12,192 vertex charts, regions A, B, C with
  4,534 branch-and-bound leaves; chart lemmas CH-START, CH-REGION added to verify_charts.py); 26 verifiers pass; ledger
  37/10/69/0 (the lemma is listed as an analytic entry, S134_threshold). Next: STRENGTHENED-BOUND, G(max form - R) >= 0
  on the same charts with homogenized parameters for the bounded regions (notes/WLEMMA.md section 4), then the d1 value of
  the four tight parts, then coverage (C157_cover, C157_d1bnb). Commit messages: /tmp/cmsg26.txt next.

## v2.16 (2026-12-05): C157_d1 closed for every length (notes/D1_G.md)

- VALUE: model value of the four tight parts = V; V W1 = G(W1 - R); MONO (2 M - R + Y + Delta >= 0) makes G increasing on
  [M, W* + 1], so G(M - R) >= 0 at a rule-form lower bound M (or a mixture) suffices; G2 (M >= Y) or exact H = M G.
- HOMOGENIZATION: bounded groups conv{V0, V1} + cone as (V0 + u V1)/(1 + u) + cone; atoms affine per group, tau factors;
  equals the vertex charts of lib/wlemma.seg_regions; exact rational point checks.
- REGIONS: 1,989 layouts (m1 172, m2 818, m3 999), branch-and-bound on integer parameters only, leaves re-checked.
- SIX other parts on rule-form domains; COVER: 37 shape classes of (path, j, s) for every length in the 24 configurations.
- Ledger: C157_d1, C157_d1bnb, C157_cover mapped to verify_nonexit.py (replacement of the archived runs, ledger.py comment).
- Tools: lib/d1g.py, verifiers/verify_nonexit.py (--resume, checkpoints out/nonexit_ckpt_<mode>.jsonl), tests/test_nonexit.py.
- Next: kinds (b), (c) (C157_b4, C157_btop, C157_cb3, C157_cb12, C157_cpre, C157_charts) with lib/transport.py; premises
  S78-S109, S99-GENERATORS; S135. Commit messages: /tmp/cmsg28.txt next. (Done in v2.17, see below.)

## v2.17 (2026-12-05): runner, negative tests, kinds (b) and (c) (notes/KIND_BC.md)

- Artifacts of v2.16 (commit 3790ed5) generated and checked (code zip with review/out of the run, handoff, PDFs, SHA256SUMS).
- RUNNER: test_runner kept every verifier not on a list of slow ones, so the new 33-minute verify_nonexit.py ran seven times
  (no fault, test design). Now a fixed allowlist of fast verifiers plus a mock verifier: 12 checks (exit code, last line,
  writes outside out/, incremental reuse and rerun after an input change, timeouts) in about 25 s. PASS.
- NEGATIVE-TESTS: STRUCTURE check (branch variables are integer parameters) before any search; the u_b case restored;
  test_nonexit 13/13, test_kindbc 8/8 (exchanging the interval ends favours kind (b); it is caught by VALUE-C).
- A3 audit: notes/D1_G.md section 8; new checks: lower-bound forms per layout, chart atoms against the definitions on
  explicit paths, M > 0 for H leaves.
- KIND-B: f = last non-carrier tier in the role of s; shrink (D(X_{f-1} - 1) - 1) Q3 (Lemma S128); 22 parts close on rule-form
  domains in all 20 configurations, j = L - 3 included (C157_b4, C157_btop).
- KIND-C: all-C_0 words; shrink k D(X_{f-1} - 1) Q3 (Lemma S130: k = 2 for n_f >= 2 is essential); six parts on domains; the
  four tight parts by the value lemma with Delta = 0 and R_c on 2,592 layouts (C157_cb3, C157_cb12, C157_cpre, C157_charts).
- Ledger 46/7/63/0; S151 open ids 22; analytic premises still hand proofs: S78-S109, S99-GENERATORS, ROW-SPECIFIC.
- Corollary S135: every computational obligation independent; premises S78-S109 and S99-GENERATORS remain (S135 not complete).
- Next: premises S78-S109 (decoupled criteria), S99-GENERATORS (generator list (a)-(e)); H2 classes S88, S90-S92, S137/S139,
  S140, S149, S150 (S151_MAP.tsv); manuscript: Methods version, new lemmas (notes/GENERAL_LEMMAS.md). Commit messages:
  /tmp/cmsg29.txt next.

## v2.18 (2026-12-05): premises S78-S109 and S99-GENERATORS closed (notes/S78_BOX.md)

- verify_boxes.py (new, 29 verifiers, under 1 s): level-1 letter dynamics and the decoupled criterion (C1)-(C3); U ratio
  bound |y| <= 2 Pi - 2; Lemma S78 with a rational theta = (1 + rho_0) W^2/(W^2 - 6 (Pi - 1)) - 1; gamma <= 2/W,
  theta <= 3 Pi_j/W and the transport box for W + 1 >= 8 Pi_j; the regions of Proposition S109 from W* + 1 > beta_j;
  the generator list (a)-(e) of Lemma S99 from the level-2 blocks of the 37 middle letters. test_boxes 9/9.
- Ledger: premise ids still hand proofs: none (S78-S109, S99-GENERATORS, ROW-SPECIFIC of P145_c2 now proved); analytic entry
  S78_S99_premises. Independent 46/116 (unchanged: premises are not rows). S151 open ids 22 (H2 classes S88, S90-S92,
  S137/S139, S140, S150).
- S134 and Corollary S135: every computational obligation and every premise independent; the combining steps (Lemma S126,
  Lemma S133, Corollary S135) are proved in the text (S126 also in verify_premises.py, S133 in verify_transport.py).
- Next: H2 classes in S151_MAP.tsv (S90-S92: P112_sym, P113_*, P114_*; S88: P103_verify, P105; S137/S139; S140; S150),
  manuscript (Methods version, the new lemmas), full run before publication. Commit messages: /tmp/cmsg30.txt next.

## v2.19 (2026-12-05, partial): BOX-AUDIT, S134/S135 chain

- BOX-AUDIT: the rational theta of Lemma S78 is derived directly (carrier factors 1 + 6 n_i/W^2, sum n_i <= Pi - 1,
  prod (1 + x_i) <= 1/(1 - sum x_i) for x_i >= 0 and sum x_i < 1, checked in verify_boxes.py); the claim that it exceeds
  the exponential form was wrong (Pi = 2, W = 15) and is removed. The paper's own Proposition S91 already uses
  e^t <= 1/(1 - t). gamma, theta <= 3 Pi/W and the transport box follow from the rational form (CONST).
- S134-COMPLETE, S135-COMPLETE: notes/S135_CHAIN.md (generators -> core + box slack -> decoupled criterion, each step
  with its verified obligations); ledger analytic entry S135_chain (hypotheses and certificates verified independently).
- REVISION_MAP.tsv: manuscript changes collected for the S151 completion.
- Not started in v2.19: S90-S92 (P112_sym, P113_kp, P113_vert (diagnostic), P113_cert, P113_open, P113_bad, P114_cone,
  P114_sym), S88 (P103_verify, P105), S137/S139 (P159, L160, P161, P161_13, P161_2, P161_2x), S140 (P162), S150 (P172_*).
  Notes for S90-S92: rise at L - 2, cut L - 3; Proposition S91 tests 21,454 K/P rows with the box of Lemma S78 at Pi' and
  the bounds of Lemma S89 (z >= 2 kappa (a + 1), Pi' <= z/(kappa (a + 1)), kappa = b (c + 2)); Proposition S90 is the
  identity s_f - (a + 1) beta_{L-3}(z~, x~) = rho - alpha X' - gamma Z' = Q_L(W) (Lemma S89 closed forms); the boxes of
  verify_boxes.py apply at any cut. Commit messages: /tmp/cmsg31.txt next.

## v2.20 (2026-12-05, partial): S90 identity, S91 (C2)/(C3), diagnostic row (notes/RISE2.md)

- verify_rise2.py (new, 121 s; 30 verifiers): Lemma S89 bounds from the rule form beta_{L-1} (z >= kappa (a + 1) Pi' + b c);
  the support-function claim of Lemma S68 by induction from Lemma S64 and the exchange symmetry; Proposition S90 for every
  even T (tail V = mid-037 x C0:10/01 x last-254 from the database; closed forms of the main last form; Q_L = rho - alpha X'
  - gamma Z'); Lemma S78 for W + 1 >= 6 Pi; (C2), (C3) for all 46,420 K/P rows of the class (no splits). test_rise2 8/8.
- Ledger: P112_sym, P113_kp independent (48 of 115 needed); P113_vert classified as diagnostic (ledger.py DIAGNOSTIC,
  reason kept; not counted); S151 open ids 19.
- Open in S90-S92: (C1) for the U parts (P113_cert 44 vertices + 3,789 in cones, P113_open 125, P113_bad 48 coupled
  tails), P114_cone, P114_sym. Plan: (C1) is concave in (s_f, s_U) (h convex, positively homogeneous), so it suffices to
  prove it at generators of a cone containing all U parts: 35,506 distinct U parts of the class (verify_rise2 enumeration);
  support function of H_{L-3} in a general direction from the two-ended recursion of Lemma S64 (p = h(u), q = h(-u)).
  Commit messages: /tmp/cmsg32.txt next.

## v2.21 (2026-12-06, partial): U parts of the words rising at L - 2 (notes/U_PARTS.md, review/explore/v221)

- U-CONE-LEMMA: F(v) = s_f - h(-s_U) positively homogeneous and superadditive (h sublinear); h_D <= h (written, notes).
- Exploration (not certification): of 35,506 distinct U parts, 35,082 pass the sided bounds on the domains
  lam beta_{L-1} + (1 - lam) beta_L (with splits of a, b, c); 424 remain; splits on n_0, S0, S1 do not help.
- Not started: U-COVERAGE comparison (2,640 difference), P113_bad (coupled), DEAD-BELLMAN, P114_sym, P114_cone.
- Next: cone certificates for the 424 (constants or nonnegative polynomials, exact), or a sharper support-function bound from the
  two-ended recursion of Lemma S64; then a verifier for P113_cert/P113_open. Commit messages: /tmp/cmsg33.txt next.
- v2.21 continued: constant-coefficient cones fail for the 424; 47 of them have F < 0 at W* on explicit even-T paths
  (coupled, P113_bad); the S-procedure with Q_{L-1}, Q_L closes 10; 414 remain (notes/U_PARTS.md, explore 6-8).
- v2.21 continued (2): diagnosis of the 369 non-coupled open parts (explore 9-11): the support-function bounds are loose in
  same-sign and axis directions; next step is a diagonal support lemma (h_t(1, 1) = X - Z at even t on samples; a bound for
  h_t(-1, -1)) and then the coefficient tests; 3 more parts fail (C1) on odd-T samples (coupled).

## v2.21.3 (2026-12-06): P113_cert and P113_open closed (notes/U_PARTS.md, verifiers/verify_uparts.py)

- verify_uparts.py (new, 210 s; 31 verifiers): U-DIAG (h_t(+-(1, 1)) <= Pi_t - 1, base H_0, step Lemma S64), U-REGION (region
  variables and the forms beta_{L-1}, delta_{L-1}, beta_{L-2}, beta_0, last forms of both parities for every length; the
  constraints G are the Theorem 25 forms), U-CERT (35,457 of 35,505 U parts: 31,163 crude, 4,294 by the 8 sided pieces with
  LP-found rational multipliers checked exactly, base domain, no splits), U-COVERAGE (35,505 = 32,866 from the 24 generator
  single letters, the paper's count, + 2,639 only from the 13 others), U-COUPLED (48 parts with exact F < 0 at a W above
  every Theorem 25 root on explicit paths: (C1) false, P113_bad), U-PIECES (the piece bounds = the premise statements). test_uparts: 16 damages.
- Corrections: the U part count is 35,505 (35,506 was an off-by-one), the difference to the paper is 2,639; the coupled
  set has 48 U parts (47 + 3 before, two were rounding artifacts).
- Ledger: 50 of 115 needed obligations independent (P113_cert, P113_open by U-* entries + PREM-SIDED, PREM-S64; premises S113-WSTAR, S112-S113-LAST,
  definition of W*); S151 open ids 17; 31 of 31 verifiers (incremental 2026-12-06T10:26:32); test_uparts 16/16, test_ledger 21/21, test_runner 0 failures.
- Open in S90-S92: P113_bad (48 coupled parts with their K/P rows, Theorem S85 at the cut L - 3), DEAD-BELLMAN,
  P114_sym (6), P114_cone (42). Commit messages: /tmp/cmsg35.txt next.

## v2.22 (2026-12-06): S90-S92 closed (notes/COUPLED.md, verifiers/verify_coupled.py)

- COUPLED-COVERAGE: all 85,440 products enumerated without deduplication; the 48 coupled U parts come from exactly 48 tails, one
  generation path each (the deduplication of verify_uparts.py loses nothing), mirror closed (24 pairs), single letter C0:10/00 or
  C0:10/01, K and P rows both nonzero, u_1, u_2 >= 0.
- P113_bad (alive words): value >= s_f - h_T(-s_U) + E - |s_c|, E = k_1 (W - m - 1) - |k_2| (m + 1), m = 2 Pi' - 2 (carrier action
  on the tail from the C0 block, g <= n - 1, |v| <= n, W >= 2 Pi' - 3, BOX-UBOUND); P rows mirrored; all 48 tails, both parities,
  plain coefficient tests (E dominates).
- DEAD-BELLMAN (upper bound): G_T(-w) <= max_tau C_tau, C_tau = Lambda S_tau + E_same M - E_other m, S_0 = n_0 (M - m), X stops,
  chain of ratio -(n + 1), carriers of ratio n - 1 and -1 dominated (t = 1 by the stop); checked symbolically on the database
  tables, cross-checked against the exact recursion. The simpler bound (X' - 1 - [T odd]) M is too weak (fails by up to 24 % of s_f).
- P114_sym, P114_cone (dead words, Proposition S92): certificates for every stop tier (tau = 0 and tau >= 1 with Q_tau and
  z >= beta_tau in the tau variables), both parities of T and tau, both stop branches, both orders, all 48 U parts on the base
  domain. This replaces the paper's 6 identities and 42 cone certificates; the cone lemma is not needed.
- S90-S92-COMPLETE: ledger analytic entry S90_S92_chain (notes/COUPLED.md section 5). Ledger: 53 of 115 needed obligations
  independent (P113_bad, P114_sym, P114_cone added); S151 open ids 14; 32 of 32 verifiers (incremental 2026-12-06T16:39:12);
  test_ledger 21/21, test_runner 0 failures.
- verify_coupled.py (189 s, 32 verifiers), test_coupled.py 17/17. verify_uparts.py reordered (certificates before the product
  enumeration, 360 s), test_uparts.py 17/17 (new: witness with W rounded below W*).
- Next: S88 (P103_verify, P105), S137/S139, S140/S149, S150, S151 integration (REVISION_MAP.tsv), then the manuscript revision
  and the no-cache full verification. Commit messages: /tmp/cmsg37.txt next.

## v2.23 (2026-12-06): S88 - P105 closed, P103_verify partial (notes/S88.md, verifiers/verify_s88.py)

- Class rising at L - 1 (cut L - 2): 3,792 products, 2,907 tails, 1,716 U parts, 1,178 K/P rows (= the paper).
- P105: every K/P row passes k_1 >= 0, E >= 0, E - |s_c| >= 0 with m = 2 Pi_{L-2} - 2 (S88-KTERM, S88-KP), all T, plain coefficient
  tests. Independent.
- P103_verify (partial): (C1) for 1,660 of 1,716 U parts (1,650 base, 8 split, 2 with T >= 4). 24 first-family U parts have
  exact witnesses F < 0 at T >= 4 (compensation needed: S71, S85, S86, S87). 32 vertex-type parts (last FC + X or C1 + FC, and
  mirrors; Propositions S80, S81) hold numerically (about 7 % at even T, tight at odd T) but the 8-piece bound is about 9 % short
  at even T; the full-support chain bound (explore/v223) is exact on samples but its certificates fail for odd stop tiers at
  even T, a = b = 1, c >= 3 (margin -> 0 as c grows). Open.
- Correction: for even T, Theorem 25 has an extra last form (lib/h1 'L+1'); the U-COUPLED witnesses of verify_uparts.py now lie
  above its root too (still 48). No certificate used that form.
- Ledger: 54 of 115 independent; S151 open ids 13; 33 of 33 verifiers (incremental); test_s88 13/13, test_ledger 21/21,
  test_runner 0 failures, test_uparts 'W rounded below W*' rejected after the change.
- Next: the 32 vertex-type U parts (exact chain bound with a sharper treatment of large c, or the paper's S73/S74/S76 identities),
  then the first family (S71, S85, S86, S87), then S137/S139, S140/S149, S150, S151. Commit messages: /tmp/cmsg39.txt next.

## v2.24 (2026-12-07): S150 closed (notes/SHORT.md, verifiers/verify_short.py); S88 vertex parts explored

- Proposition S150 (P172_1, P172_c2, P172_c3, P172_o2, P172_o3): every connected generator word of closed and open-start paths with
  T = 2, 3 is >= 0 above W* (778, 27,914, 4,567, 206,266 nonzero values; 6 and 10 with a threshold form, as in the paper), the 26
  one-tier open problems positive for W >= 2n - 1 < W*(n', n). Words from the database generators (Lemma S55 for the other letters;
  some bound >= 2 n_t - 1 on every tier). T = 2 thresholds from Theorem S47 (hand proof; its forms equal lib/h1), T = 3 and open
  paths from the forms of lib/h1 (beta >= delta, monotone in n'). verify_short.py 35 s; test_short 7/7.
- At T = 3 the counts differ slightly from the paper's alphabet (27,914 vs 28,066 closed, 206,266 vs 206,158 open); both alphabets
  generate all letters, so the conclusion does not depend on it.
- S88 vertex-type U parts (P103_verify): (C1) is tight for them (odd T margin 0; even T margin -> 0 as a = c -> infinity); the sided
  bound fails at even T; the chain bound with the tau = 1 slice (exact h_0, extra last form) certifies 16 of 32 in exploration; the
  other 16 fail in a, b, c >= 3 (asymptotically tight). P103_verify stays partial.
- Ledger: 59 of 115 independent; S151 open ids 8 (P103_verify, P159, L160, P161, P161_13, P161_2, P161_2x, P162); 34 of 34 verifiers
  (incremental); test_ledger 21/21, test_runner 0 failures.
- Next: S137/S139 (P159, L160, P161, P161_13, P161_2, P161_2x), S140 (P162), then P103_verify (asymptotic treatment of a, c ->
  infinity, or the paper's S73/S74/S76 identities) and the first family. Commit messages: /tmp/cmsg41.txt next.

## v2.25 (2026-12-07): S137, S139, S140 closed (notes/S137.md, notes/S139.md, notes/S140.md)

- P159 (Proposition S137, Lemma S136): verify_s137.py; rule-form bounds, Lemma S136 (c), the 42 level-1 last generators
  (24 mixed, 12 K/P-only, 6 U-only), 120 K/P checks, 22 (C1) parts, 8 mixed parts by alive and dead certificates.
- L160, P161, P161_13, P161_2, P161_2x (Lemma S138, Proposition S139): verify_s139.py, lib/lev2.py; Lemma S93 from the
  database; sided bounds propagated by every letter (U-DIAG not used: the extra points violate its base at n_0 = 1); point
  starts with 4 split; Step 1 (703 pairs), Step 3 (16 KP parts), 56 special pairs (last-175/181/247/255) with alive certificates
  for every KP source and dead certificates by DEAD2 (the dead support for every direction: 16 of the 56 have t_U of mixed sign).
- P162 (Proposition S140): verify_s140.py; 106 starts x 48 generator rows above n_0 M (3 n_L + 4) - 2 < W*.
- Negative tests: test_s137 16/16, test_s139 16/16, test_s140 6/6. Classified on the way: 6 inappropriate damages (true
  claims or damages outside the checked set; replaced) and 1 verifier defect (verify_s139 did not compare the FC/C1 source
  bounds with the leads; fixed, rejected now).
- S88 residue persisted: research/S88_RESIDUE.json (1,660 certified; 24 first-family coupled; 32 vertex-type: 16 certified in
  exploration only, 16 open; S81 sided failure about 6 % at even T, path [2, 1, 2, 1, 1, 1, 3, 8]).
- S149 chain: the proof combines S141-S148 and Step 3 of S139; the S151 map omitted S141-S148 and Lemma S138. Added
  (s151_map.py): 14 obligations of S141-S148 are RERUN_OUTPUT_ONLY. S151 map open: P103_verify + these 14 (15 ids).
- Ledger: 67 of 115 needed obligations independent (48 not; L115 = Lemma S93 now by S93-PROJ; outside the map: dependencies of S88 (S61-S87), S98 (S93-S97),
  the S101-S120 route of S135, and Lemma 8 / Theorems 13-15 / Section 7 rows).
- REVISION_MAP: S150 alphabet (paper 28,066 / 206,158 vs database 27,914 / 206,266), S138 (b), (d), S139 Step 2, S140 counts.

## v2.26 (2026-12-07, partial): dependency closure, Lemmas S61/S62/S72, S141/S143/S146

- Priority A (notes/DEPENDENCIES.md): review/deps extracts 595 candidate dependencies from the LaTeX; 54+ documented overrides;
  deps/closure.py is fail-closed (tests/test_deps.py, 9 damages refused). STRUCTURE CLOSED, 117 results in the closure of
  Theorems S151 and 25. Found missing from the old map: S95-S97 (L117, P118, P119) and the S88 paper route (11 rows).
  OUTSIDE-MAP-AUDIT of the 33: REQUIRED-OPEN 14 (S88 route 11, S95-S97 3), REPLACED 14 (S101/S103 by TR-S125; the 11 rows
  of the old S135 route by S135_chain; L88 by C3D-CONE), INDEPENDENT 3 (L83, L84, L94, new), OUTSIDE-S151 3 (L6_split,
  P13_faces, S5_switch: main-text results outside the closure of Theorem 25).
- verify_letters.py (L83, L84, L94), verify_s141.py (L163a, L163b, L165, L168_0, L168_a); P170, P170a, P170b REPLACED by
  SHORT-O2/O3 (S148 is a case of S150).
- Ledger: 75 of 115 independent; closure: INDEPENDENT 75, REPLACED 17, OUTSIDE-S151 3, REQUIRED-OPEN 20 (S144, S145, S147: 6;
  S95-S97: 3; S88 route: 11, which becomes REPLACED once S88 and Theorem S151 have independent routes).
- Next: the W bound W* + 1 >= n_L X'_{L'-1} + 2 (needed for j = L - 1), S145, S147, S144; S95-S97; P103_verify.


## v2.27 (2026-12-08): dependency hardening, extended-path bound, S144/S145/S147, the bounce class (S95-S97)

- 報告言語（v2.27 指示）: ユーザーへの報告（進捗・結果・数学的説明・完了判定・失敗・次工程の提案・引継ぎ
  プロンプト）はすべて日本語で行う。本文は800字以内、リンク・完全な SHA-256・再現手順は別に示す。原稿・コード・
  ID・ログ・README は英語のままでよい。以後の版でもこの規則を継承する。
- DEPENDENCY-HARDENING (notes/DEPENDENCIES.md, deps/REPLACEMENTS.tsv, deps/PARTS.tsv): self-loops refused; REPLACED needs
  an audited record bound to a note section by SHA-256 (SAME: IMPLIES and routed targets; USES: every paper user routed);
  ROUTE registers its dependencies (PID:/ID: leaves); PARTWISE parts acyclic; stale output hashes and duplicate ids refused.
  test_deps 18/18. The 14 unaudited REPLACED rows became UNUSED; P170, P170a, P170b audited (SAME, SHORT-O2/O3).
  Recount (A4): old outside-map 33 -> INDEPENDENT 3, REQUIRED-OPEN 13, OUTSIDE 3, UNUSED 14; P103_verify was in the map.
- EXTENDED-THRESHOLD-BOUND (notes/EXTBOUND.md, verify_extbound.py): W* + 1 >= n_L X'_{L'-1} + 2 for every extended path
  (beta_L - c X_{L-1} - 2 >= 1 even, >= 4 odd, on the region; (1, 1, 3) regression; 900 paths). test_extbound 5/5.
- S144, S145, S147 (notes/S144_S147.md, verify_s145.py, lib/rise.py): P166, P167, P169a_0/1, P169b_0/1 INDEPENDENT
  (290 final-step cases; B1 from the exact beta'_0; tight variant o = 3). test_s145 8/8.
- BOUNCE-COMPLETE (notes/BOUNCE.md, verify_bounce.py): L117, P118, P119 INDEPENDENT. test_bounce 17/17 (one true stronger
  claim replaced). S149-COMPLETE: every obligation in the closures of Theorems S98 (38 results) and S149 (64 results) is
  INDEPENDENT or audited REPLACED.
- S88-PROGRESS (notes/S88_OBLIGATIONS.md): the 11 rows assessed one by one; none replaced; plan for v2.28.
- Ledger 84 of 115 independent; closure INDEPENDENT 84, REPLACED 3, OUTSIDE-S151 3, UNUSED 14, REQUIRED-OPEN 11 (P103_verify,
  P103_sym, P103_sym2, T93, T95, T96, T98, T106, T107, P108, P109). 42 of 42 verifiers (incremental).
- Next: the S88 route (notes/S88_OBLIGATIONS.md order), then PRIORITY7. Commit messages: /tmp/cmsg51.txt next.

## v2.28 (2026-12-10): Theorem S88 completed by an independent route; REQUIRED-OPEN 0

- 報告言語：利用者への報告はすべて日本語（v2.27 の規則を継承）。
- T106-MAPPING (verify_firstfam.py FF-MAP, review/out/t106_map.json): 240 first-family tails (the paper's count), 240 distinct
  U parts; 216 direct (U part certified, K/P rows of S88-KP), 24 compensated. The paper's 204/16/20 split is not listed tail by
  tail; the correspondence is by count and kind.
- VERTEX-32 (notes/VERTEX.md, lib/vertex.py, verify_vertex.py): exact chain decomposition of h_{L-2}; at the stop on L - 2 the
  smaller-side options are compared with the chain carrier (Lc from the constant letters) instead of the sided bound, and at
  even T the stop is evaluated in the slice tau = 1 with the extra last form. 32 parts, 2,976 inequalities, base domain.
  VX-S81: the Table S4 vertices V1, V4, V5, V7-V10 and mirrors are certified U parts (S80, S81 hold for them).
- FIRST-FAMILY (notes/FIRSTFAM.md, lib/firstfam.py, verify_firstfam.py): the 24 tails by K/P-alive compensation (S88-KTERM)
  and the dead chain bound (stop letters X, uT; carriers of ratio -1, n - 1 dominated, FF-DOM), with Q_0 and Q_{L-2}.
- S88-COMPLETE: ROUTE S88 -> S88_route. Closure: INDEPENDENT 88, REPLACED 3, OUTSIDE-S151 3, UNUSED 21, REQUIRED-OPEN 0.
  T93, T95, T96, T98 (S71, S73, S74, S76) and T107, P108, P109 (S85-S87) are UNUSED: not re-proved, no longer used.
- Negative tests: test_firstfam 10/10; test_vertex (see BENCHMARKS_v2.28). The tests found a verifier defect: an out-of-range
  certificate index raised IndexError instead of a rejection; lib/vertex.check_cert now rejects malformed certificates.
- Ledger 88 of 115 independent; 44 of 44 verifiers (incremental).
- Next: manuscript revision (REVISION_MAP rows of v2.27-v2.28, in particular the new proof of Theorem S88 and the status of
  S71-S87), then the full no-cache verification in a fresh environment before publication. Commit messages: /tmp/cmsg53.txt next.

## v2.29 (2026-12-10/11): manuscript revised to the verified routes; no-cache full verification; publication candidate

- 報告言語：途中経過・最終報告・引継ぎを含め、利用者への報告はすべて日本語（v2.27 以来の規則を継承）。原稿・コード・ログ・README は英語。
- Sources: master `preprint_main.md` + pipeline `journal/` (r8, r9, r10 edits); the v2.16 LaTeX recompiles to the v2.16 PDFs;
  a clean rebuild from the source archive gives identical LaTeX. Source archive: enzyme-loading-source-v2.29.zip.
- Manuscript: new proofs of Proposition S82 and Theorem S88; the 11 results of the earlier route marked "Not used in the
  verified proof"; every REVISION_MAP row closed (r9, r10); Methods and statements updated. Theorem 25 forms audited against
  lib/h1 and the rule (audit/threshold_forms.py).
- Ledger from the revised LaTeX: INDEPENDENT 90 (L6_split, S5_switch covered by COMP-L8, MOD-CLAMP, MAPK-1), REPLACED 3,
  UNUSED 21, OUTSIDE-S151 1 (P13_faces, archived run), REQUIRED-OPEN 0.
- No-cache full run (release_check_v2.29/): 44 of 44 after the rerun of verify_composition.py (OOM kill beside stale
  processes); negative tests rerun except the five long test_core_* (not rerun: about 40 h; unchanged since 2-4 Dec).
- Next: the author's final check; then GitHub Release, Zenodo publication (reserved DOI in CITATION.cff and the paper to be
  confirmed), JMB submission. Commit messages: /tmp/cmsg55.txt next.

## v2.30 (2026-12-13): final publication candidate; DOI status; S81; P13_faces; core negative tests

- 報告言語：途中経過（ツール呼び出しの間の説明を含む）、最終報告、引継ぎのすべてで、利用者への報告は日本語（v2.27 以来の規則。v2.29 で英語の途中報告が 2 回あり、利用者から指摘された）。原稿・コード・ログ・README は英語。
- DOI 10.5281/zenodo.24453096: not registered at DataCite, doi.org "DOI Not Found", Zenodo record and API 404 (2026-12-13).
  Reserved-in-draft cannot be distinguished from not reserved without the author's account. The paper says "will be
  archived ... under the DOI reserved for the record"; journal/zenodo_doi.txt (pending/published) switches the wording.
  CITATION.cff has no DOI until publication; README no longer says "deposited".
- Proposition S81: stated for W >= W*, proved through the certificates of Proposition S82 (VX-S81); old proof (insufficient
  at even T) in review/history/EARLIER_ROUTE_S81.md. The other ten earlier-route results kept with their notes.
- P13_faces: cross-check of T18_unsafe (ledger.py CROSS_CHECKS); Proposition 15 rests on Theorems 13 and 14 (all sizes,
  through the unsafe side of Theorem 18). audit/P13_FACES_AUDIT.md, audit/table1_thresholds.py.
- Manuscript audit (r11_edits.py): Section 9 -> 7 in the ledger paragraph, Fig. 3 caption (Theorem 12 -> 14; the wrong edge
  had been registered as CONTEXT 15 -> 12, removed), two garbled file names, one overfull line, "archived release v1.1"
  -> tagged release, working version v2.30, verifiers "not a review by third parties".
- Closure from the v2.30 LaTeX: INDEPENDENT 90, REPLACED 3, UNUSED 21, REQUIRED-OPEN 0. Ledger with the outputs of the v2.29
  full run (evidence 2026-12-11T03:15:08).
- Core negative tests (release_check_v2.30/): b23 11/11, s1 18/18, d23 14/14, t1 17/17, t23 13/13 (73/73, about 2.2 h on two
  runners). Verifiers unchanged (351 input hashes equal to RUN_completed.json of v2.29); full run not repeated.
- Next: the author's confirmations (AUTHOR_CONFIRMATION_JA.md), Zenodo DOI, then the release checklist. Commit messages:
  /tmp/cmsg57.txt next.

## v2.31 (2026-12-13): external audit response; final publication candidate

- 報告言語：途中経過（ツール呼び出しの間の説明を含む）、数学的説明、障害報告、検証結果、最終報告、引継ぎのすべてで、利用者への報告は日本語。英文原稿、補遺、カバーレター、コード、識別子、README、ログは英語でよい。
- External audit (v2.30): PRIORITY7-MATHEMATICAL COMPLETE; four items fixed in v2.31:
  A. closure.py: ROUTE self-reference refused (was dropped by G[a] = new - {a}); replacement edges (owner -> replacing
     results); cycles searched in the S151 and main-text closures (5 CONTEXT rows for remarks found); test_deps 24/24
     (7 new; the v2.30 closure rejects 17/24).
  B. Online Resource S3.5-S3.6: earlier route removed (history/EARLIER_ROUTE_S3_5_S3_6.md; numbers S71, S73-S77, S80, S81,
     S85-S87 left unused via journal/numbering_pinned.json); S89-S92 proved as in the verified route; S3.8 route paragraph;
     ledger HISTORY rows (T93, T95, T96, T98, T107, P108, P109, P103_sym, P103_sym2). Closure INDEPENDENT 88, REPLACED 3,
     UNUSED 14, REQUIRED-OPEN 0. Online Resource 79 pages, 140 numbered results.
  C. Theorem 13: the 27-motif limit is a remark (weight gap from research scripts only; unregistered).
  D. audit/threshold_forms.py and table1_thresholds.py fail closed; tests/test_audit.py 9/9.
- Verifiers, lib, certificates unchanged (44/44, 351/351 inputs, 52/52 outputs vs RUN_completed.json of v2.29): full run
  and the 73 core damages inherited, not repeated. Next commit message: /tmp/cmsg59.txt.
