# Exploration v2.21 (not a verifier; not counted)

Scripts that measure the (C1) test for the U parts of the words rising at L - 2 (cut L - 3). Inputs: the tails pickle
written by rise2_probe.py (generators of certificates/generator_cones.json; 57,188 distinct tails, 35,506 distinct U parts).

1. u_pilot.py: crude bound h(d) <= X' (|d_1| + |d_2|) on the domain W + 1 = beta_{L-1} + w: 31,164 pass, 4,342 fail.
2. u_refine.py: exact sided bounds (lib/c1 docstring; PREM-SIDED), both cut parities, orders tested both ways: 764 more.
3. u_dom.py: domains W + 1 = lam beta_{L-1} + (1 - lam) beta_L + w (beta_L of both parities), splits a, b, c in {1, 2, >= 3}:
   2,794 + 360 more; 424 remain (u_still2.pkl).
4. u_dom2.py: further splits on n_0, S_0, S_1 and lam in k/8: none of the 424 closes.
5. u_cone1.py: 8 of the 424 are positive constant multiples (in s_U) of proved parts.
Next: cone certificates for the 424 (F(v) = s_f - h(-s_U) is positively homogeneous and superadditive, and adding e_f helps),
or a sharper support-function bound from the two-ended recursion of Lemma S64.

v2.21 continued (2026-12-06):
6. u_lp2.py: cones with constant coefficients over the 35,081 passed parts (LP on the s_U identity, exact identity
   required): 218 of the 424 have no such cone, 206 have one whose s_f slack is negative at sample points.
7. u_exact3.py: the exact support function from the recursion of Lemma S64 on explicit prefixes, W = W* (roots of the
   rule forms and of the even-T last form): 47 of the 424 have F < 0 for some even-T path: (C1) fails for them; they are
   the coupled parts (the paper: 48 coupled tails, P113_bad), to be treated with their K/P parts.
8. u_sproc2.py: S-procedure F - mu_1 Q_{L-1} - mu_2 Q_L >= 0 (Q >= 0 for W >= W*; last forms of both parities): 10 more;
   414 remain (about 47 coupled, the rest with F >= 0 at W* but not certified by the coefficient tests).
9. u_diag.py: for the 369 non-coupled open parts, the exact F (support function by the recursion of Lemma S64) on explicit
   paths is >= 0 already at W = beta_{L-1} - 1 for 243, needs W >= W_L for 65, needs W* (an earlier tier) for 58; 3 fail even
   at W* on odd-T samples (more coupled parts).
10. u_diag2.py: the sided bounds are exact for mixed directions on the larger side at even t, up to 1.5 times the exact value on
   the smaller side or at odd t, up to 2 times on axis directions, and up to 3.6 times for same-sign directions.
11. h_axis.py: on samples, h_t(e_i) = X at even t, h_t(-e_i) = X at odd t, and h_t(1, 1) = X - Z (even t), h_t(-1, -1) = X - Z
   (odd t); the other diagonal value has no such form and grows with the next tier size.
12. u_sproc3/4/5.py: the same-sign bound with Pi - 1 and mixture domains of beta_{L-1}, beta_{L-2}, beta_0, beta_L: 414 -> 274.
13. u_psatz.py (pieces with undetermined signs fail), u_psatz2.py (8 sign/order pieces with piece constraints as multipliers,
    LP over constraint x monomial): 274 -> 48; u_psatz3.py (without beta_{L-2}, beta_0): 148 left, so those forms are needed.
14. u_exact4/5.py: W rounded up (not down) and odd-T paths: exactly 48 coupled parts (45 even-T, all 48 odd-T); parts 30 and 354
    of step 7 were rounding artifacts. chk_forms.py: region forms = domains.rule and h1.Path.forms on 300 paths.
15. u_cert.py: certificates for all 35,505 parts (31,163 crude, 4,294 pieces on the base domain, 48 open = coupled), 225 s;
    checked by verifiers/verify_uparts.py. cov.py, cov2.py: no part is a positive integer multiple of another; 32,866 come from
    the 24 generator single letters, 2,639 only from the 13 others.
