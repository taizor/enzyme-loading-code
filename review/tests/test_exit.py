"""Negative tests of verify_exit.py (v2.14), through tests/dmg.py.

    python3 review/tests/test_exit.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json']
NONE = []
CASES = [
    ('every configuration declared feasible', NONE,
     lib('exitd.py', "    return not (cf['PARAM'] == 'I' and cf['s2'] == 'one' and cf['lodd'] != cf['jodd'])", "    return True"), 'impossible parity'),
    ('one-tier S2 with the offset of the other parity', NONE,
     lib('exitd.py', "        e2 = Q2 - 1 if cf['lodd'] else 0 * one", "        e2 = 0 * one if cf['lodd'] else Q2 - 1"), 'chart'),
    ('X_j with the parity of j reversed', NONE,
     lib('exitd.py', "    Xj = (a + 1) * Xjm1 + (a if cf['jodd'] else 0)", "    Xj = (a + 1) * Xjm1 + (a if not cf['jodd'] else 0)"), 'chart'),
    ('exit lead claimed >= W - n + 2', NONE,
     ver('verify_exit.py', "        check(pos_nw(lead.subs(sb) - (W - n)), f'{nm}: lead >= W - n for |z| <= 1')",
         "        check(pos_nw(lead.subs(sb) - (W - n + 2)), f'{nm}: lead >= W - n for |z| <= 1')"), 'lead'),
    ('main last form with (2 n_L + 3) G in delta', NONE,
     ver('verify_exit.py', "dm = (2 * nL + 1) * Gs + 2 * nL * f1 * (mm + 1)", "dm = (2 * nL + 3) * Gs + 2 * nL * f1 * (mm + 1)"), 'LASTEVEN'),
    ('D doubled (transport intervals twice as wide)', NONE,
     lib('exitd.py', "    DW = W1 + 2 * (q['a'] + 1) * q['Xjm1']\n    rW", "    DW = 2 * W1 + 2 * (q['a'] + 1) * q['Xjm1']\n    rW"), 'C157'),
    ('DOMAIN: beta_s taken as enough (180 replaced by 112)', NONE,
     ver('verify_exit.py', "    hi_v, hi_w = kind_d_min(ns_ce, 2, 3, Fq(180), ci_, blk_)", "    hi_v, hi_w = kind_d_min(ns_ce, 2, 3, Fq(112), ci_, blk_)"), 'DOMAIN'),
]

if __name__ == '__main__':
    sys.exit(main('verify_exit.py', CASES, DATA, sys.argv[1:]))
