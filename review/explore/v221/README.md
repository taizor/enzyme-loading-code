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
