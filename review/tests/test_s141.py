"""Negative tests of verify_s141.py (v2.26): a triangle point outside H'_1, a lost start, the octagon with the small sides
without e, the wrong e recursion, a stronger row claim, the wrong chain step, W bound 2 n_0 - 2.

    python3 review/tests/test_s141.py
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main, data
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json', 'certificates/s141_triangles.json']


def bad_point(d):
    k = sorted(d)[0]
    d[k][0] = ['np + 7', '-np']


CASES = [
    ('a triangle point outside H\'_1', [], data('certificates/s141_triangles.json', bad_point), 'S141A'),
    ('a start missing', [], ver('verify_s141.py', "if r['id'] in GM and K.ncols(r) == 2:\n        E = K.s53(r)\n        x = [sp.expand(sp.sympify(E.get(('000000', s), 0)).subs(n, n0)) for s in K.L1]",
                                "if r['id'] in GM and K.ncols(r) == 2 and r['id'] != 'mid-007':\n        E = K.s53(r)\n        x = [sp.expand(sp.sympify(E.get(('000000', s), 0)).subs(n, n0)) for s in K.L1]"), 'S141A: 72'),
    ('octagon small sides without e', [], ver('verify_s141.py', "    return Xv if pos != odd else Xv - 1 + ev", "    return Xv if pos != odd else Xv - 1"), 'S146A'),
    ('e recursion (n + 1) e - n on odd tiers', [], ver('verify_s141.py', "'odd, e >= 2n/(n+1)': (True, lambda e: (nS + 1) * e - 2 * nS,", "'odd, e >= 2n/(n+1)': (True, lambda e: (nS + 1) * e - 3 * nS,"), 'S146'),
    ('row claim D_1 - |D_2| >= 2c', [], ver('verify_s141.py', "sgnok(D1_ - D2_ - c, SUB3, (ap, a0, v)) and sgnok(D1_ + D2_ - c, SUB3, (ap, a0, v))", "sgnok(D1_ - D2_ - 2 * W * c, SUB3, (ap, a0, v)) and sgnok(D1_ + D2_ - c, SUB3, (ap, a0, v))"), 'S141B'),
    ('chain step of g without the 4n', [], ver('verify_s141.py', "check(sp.expand(gn - ((nn_ + 1) * g + (0 if odd else 4 * nn_))) == 0", "check(sp.expand(gn - ((nn_ + 1) * g + (0 if odd else 3 * nn_))) == 0"), 'S143'),
    ('W >= 2 n_0 - 2 for the hull', [], ver('verify_s141.py', "SUB3 = {npr: 1 + ap, n0: 1 + a0, W: 3 * (1 + a0) - 1 + v}", "SUB3 = {npr: 1 + ap, n0: 1 + a0, W: 2 * (1 + a0) - 2 + v}"), 'S141'),
]
if __name__ == '__main__':
    sys.exit(main('verify_s141.py', CASES, DATA, sys.argv[1:]))
