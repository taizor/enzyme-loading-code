"""Negative tests of verify_short.py (v2.24): a missing generator, a missing zero-variable letter, a sign flip, a wrong S47 form,
a too weak W >= 2n - 1 bound, a wrong one-tier bound, a missing threshold multiplier.

    python3 review/tests/test_short.py
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main, data
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json']


def drop_mid(d):
    g = d['types']['mid']['generators']
    g.remove(sorted(g)[5])


CASES = [
    ('a middle generator missing', [], data('certificates/generator_cones.json', drop_mid), 'VALUES'),
    ('the zero-variable letter missing', [], ver('verify_short.py', "ME = [blk(i, L2, L1, t) for i in IDS['mid'] if NC[i] == 0]", "ME = []"), 'VALUES'),
    ('values with the opposite sign', [], ver('verify_short.py', "                if val.is_zero():\n                    continue\n                cnt += 1", "                if val.is_zero():\n                    continue\n                val = -val\n                cnt += 1"), 'VALUES'),
    ('S47 with b + 1', [], ver('verify_short.py', "a_, b_ = n1_ * (n0_ + 2) - 1, n0_ * (n1_ + 2) - 2", "a_, b_ = n1_ * (n0_ + 2) - 1, n0_ * (n1_ + 2) - 1"), 'BOUNDS: Theorem S47'),
    ('cones claimed for W >= 2n', [], ver('verify_short.py', "check(any(nn_sp(Bk - (2 * (1 + A[t]) - 1), A) for Bk in Bs)", "check(any(nn_sp(Bk - (2 * (1 + A[t]) + 10), A) for Bk in Bs)"), 'BOUNDS: W* >= 2 n'),
    ('one-tier bound W >= 0', [], ver('verify_short.py', "e = sp.expand(E_[i][(Z0, FIN)].subs(W, 2 * n - 1 + sS)", "e = sp.expand(E_[i][(Z0, FIN)].subs(W, sS)"), 'ONE'),
    ('no threshold multiplier', [], ver('verify_short.py', "    MULTS = [ctx.from_dict({(0,) * (T + 2): flint.fmpq(1)}), gW + 1, gW]", "    MULTS = []"), 'VALUES'),
]

if __name__ == '__main__':
    sys.exit(main('verify_short.py', CASES, DATA, sys.argv[1:]))
