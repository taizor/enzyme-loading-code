"""Negative tests of verify_bounce.py (v2.27): each damage turns a claim of Lemma S95 or Propositions S96, S97 into a false
one and must be rejected.

    python3 review/tests/test_bounce.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import ver, main
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json']
V = 'verify_bounce.py'
CASES = [
    ('empty letter weight 2', [], ver(V, "{(LD[i], BL[i]): 1 for i in range(4)}", "{(LD[i], BL[i]): 2 for i in range(4)}"), 'S94'),
    ('s values without W - n + 1', [], ver(V, "check(sv <= {0, W + 1, W + n + 1, W - n + 1}", "check(sv <= {0, W + 1, W + n + 1}"), 'S95 (a)'),
    ('U terms at W >= 2 n Pi - 2', [], ver(V, "Wb = 6 * (1 + pS) * (2 + PP) - 2 + wS", "Wb = 2 * (1 + pS) * (2 + PP) - 2 + wS"), 'S96: U term'),
    ('diagonal support 4 Pi - 1', [], ver(V, "Dg = 2 * (2 + PP) - 1\n", "Dg = 4 * (2 + PP) - 1\n"), 'S96: U term'),
    ('alpha at W >= n', [], ver(V, "        W3 = 3 * (1 + pS) + wS\n        als", "        W3 = (1 + pS) + wS\n        als"), 'S96: alpha'),
    ('|g| <= n', [], ver(V, "check(nn(2 + pn - ag, (pn,)) and", "check(nn(1 + pn - ag, (pn,)) and"), 'S96 (i)'),
    ('starts ||y||_1 <= 2 n_0 - 1', [], ver(V, "check(nn((2 * (1 + pn) + 1) * rs[0] - absb(rs[1]", "check(nn((2 * (1 + pn) - 1) * rs[0] - absb(rs[1]"), 'S96: start'),
    ('carriers at W >= n', [], ver(V, "ks = sp.expand(k1.subs(W, 3 * n + wn)", "ks = sp.expand(k1.subs(W, n + wn)"), 'S96 (ii)'),
    ('open starts e >= f at W >= n_0', [], ver(V, "e3 = [sp.expand(x.subs(W, 4 * n + wn)", "e3 = [sp.expand(x.subs(W, n + wn)"), 'S96 (ii): open'),
    ('first letters at W >= 0', [], ver(V, "sp.sympify(E.get((rowst, x), 0)).subs(W, 2 * n - 1 + wn)", "sp.sympify(E.get((rowst, x), 0)).subs(W, wn)"), 'S96: first letter'),
    ('beta_j >= 7 n_j Pi M', [], ver(V, "check(rl[j][0] >= 3 * ns[j] * Pi * M_ and", "check(rl[j][0] >= 7 * ns[j] * Pi * M_ and"), 'S96: beta'),
    ('|z_0| <= 2n', [], ver(V, "nn((2 * (1 + pS) + 1) * A3 - absb(z3", "nn((2 * (1 + pS)) * A3 - absb(z3"), 'S97: A >= 0'),
    ('chain |g| + |c_0| <= 2n', [], ver(V, "nn(2 * (1 + pn) + 1 - absb(gs, (pn,)) - absb(cs, (pn,)), (pn,)), f'S97", "nn(2 * (1 + pn) - absb(gs, (pn,)) - absb(cs, (pn,)), (pn,)), f'S97"), 'S97: '),
    # v2.27 log: 'KP carrier at W >= 2n' was not rejected: k' - |a_1| - |a_2| - 1 = W - 2n >= 0 already at W = 2n (a true
    # stronger claim, inappropriate test; the KP carriers need only W >= 2n, S140-LETTERS). Replaced by W >= n:
    ('KP carrier at W >= n', [], ver(V, "kc, a1_, a2_ = (sp.expand(k3.coeff(x).subs(W, 3 * n + wn)", "kc, a1_, a2_ = (sp.expand(k3.coeff(x).subs(W, n + wn)"), 'S97: '),
    ('pairing at W >= n_j M (n_L + 1) - 2', [], ver(V, "Wp = (1 + pS) * (1 + mS) * (4 * cS + 5) - 2 + wS", "Wp = (1 + pS) * (1 + mS) * (cS + 1) - 2 + wS"), 'S97: pairing'),
    ('chain bound (4 n_j + 4) M', [], ver(V, "Zb = (2 * (1 + pS) + 2) * (1 + mS) - 1", "Zb = (4 * (1 + pS) + 4) * (1 + mS) - 1"), 'S97: pairing'),
    ('level-1 last generators at W >= n_L', [], ver(V, "sp.sympify(E.get((x, '111111'), 0)).subs(W, 3 * n + wS)", "sp.sympify(E.get((x, '111111'), 0)).subs(W, wS)"), 'S97: block'),
]
if __name__ == '__main__':
    sys.exit(main(V, CASES, DATA, sys.argv[1:]))
