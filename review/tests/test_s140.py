"""Negative tests of verify_s140.py (v2.25): a too low threshold, a weaker letter bound, a lost start, a stronger KP
row or entry claim, the rule form with d = 0.

    python3 review/tests/test_s140.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main, data
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json']


CASES = [
    ('threshold n_0 M (3 n_L + 3) - 2', [], ver('verify_s140.py', "Wb = n0 * Ms * (3 * nL + 4) - 2", "Wb = n0 * Ms * (3 * nL + 1) - 2"), 'VALUES'),
    ('letter bound |g| <= n', [], ver('verify_s140.py', "check(all(nn(nv + 1 - s * gg, (uN,)) for s in (1, -1))", "check(all(nn(nv - s * gg, (uN,)) for s in (1, -1))"), 'LETTERS'),
    ('rule form with d = 0', [], ver('verify_s140.py', "beta = n0_ * ((1 + c_) * M_ * (nL_ + 2) + 2 * 1 * M_ * (nL_ + 1)) + S_", "beta = n0_ * ((1 + c_) * M_ * (nL_ + 2) + 2 * 0 * M_ * (nL_ + 1)) + S_"), 'BOUND'),
    ('KP start rows: kp >= ||lead|| against kp >= 2 ||lead||', [], ver('verify_s140.py', "check(all(sign(kp0 - s * x) in (0, 1) for x in (kt, pt) for s in (1, -1)) and sign(kp0) == 1", "check(all(sign(kp0 - 2 * W * s * x) in (0, 1) for x in (kt, pt) for s in (1, -1)) and sign(kp0) == 1"), 'STARTS: KP row'),
    # v2.25: dropping sorted(generators)[-1] was not rejected: not a three-variable start (inappropriate test)
    ('the 106 starts', [], ver('verify_s140.py', "if r['id'] in GM and K.ncols(r) == 3:", "if r['id'] in GM and K.ncols(r) == 3 and r['id'] != 'mid-105':"), 'STARTS: 106'),
    ('entry bound W lead >= ... + 2 lead', [], ver('verify_s140.py', "check(sign(W * l - zb - l) in (0, 1)", "check(sign(W * l - 3 * zb - l) in (0, 1)"), 'VALUES: an entry'),
]

if __name__ == '__main__':
    sys.exit(main('verify_s140.py', CASES, DATA, sys.argv[1:]))
