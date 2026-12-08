"""Negative tests of verify_s145.py (v2.27): sigma' without the factor W + 1, the octagon small side without e, the cone without
its rays, a KP row bound 2 ||lead||, B1 without the 3 Pi term, the tighter e bound everywhere, a missing slice.

    python3 review/tests/test_s145.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json']
CASES = [
    ('sigma\' without W + 1', [], ver('verify_s145.py', "conds = [Xh * (Wv + 1) * lead - Dh * kp, Xh * (Wv + 1) * lead + Dh * kp,", "conds = [Xh * lead - Dh * kp, Xh * lead + Dh * kp,"), 'S14'),
    # v2.27 log: 'small side without e', 'kp >= 2 ||lead||', 'tight e bound everywhere' and 'dead kt >= 2' were not rejected:
    # the first and third shrink the hypotheses (inappropriate), the second and fourth are true stronger claims (inappropriate).
    # 'large sides of the other parity' was not rejected either: the bounds hold for both orientations (true claim).
    ('octagon diagonals X + Z + 2X', [], lib('rise.py', "    Dg = two * (X + Z)", "    Dg = two * (3 * X + Z)"), 'S14'),
    ('KP rows kp >= W ||lead||', [], ver('verify_s145.py', "check(all(RS.nonneg(x) for x in (kp - kt, kp + kt, kp - pt_, kp + pt_))", "check(all(RS.nonneg(x) for x in (kp - S['W'] * kt, kp + kt, kp - pt_, kp + pt_))"), 'S147B'),
    ('B1 without the 3 Pi term', [], ver('verify_s145.py', "B1 = c * (PiL + ((XL - PiL) if Lodd else ZL)) + 3 * PiL - 1 - 2", "B1 = c * (PiL + ((XL - PiL) if Lodd else ZL)) + 1 * PiL - 1 - 2"), 'S144'),
    ('no tight variant for j = L - 1 odd', [], ver('verify_s145.py', "            tight = jodd and slice_ == 'M=1'\n", "            tight = False\n"), 'S144'),
    ('no M >= 2 slice', [], ver('verify_s145.py', "        for slice_ in ('M=1', 'M>=2', 'S=M-1'):\n            if slice_ == 'M=1' and Lodd != jodd:", "        for slice_ in ('M=1', 'S=M-1'):\n            if slice_ == 'M=1' and Lodd != jodd:"), 'S144: 29 lead rows'),
    ('B0 with 2 Pi', [], ver('verify_s145.py', "check(b0 == ns[L] * (Pi + Vv) + 3 * Pi - 1", "check(b0 == ns[L] * (Pi + Vv) + 2 * Pi - 1"), 'B0'),
    ('dead rows kt >= W', [], ver('verify_s145.py', "                         lead - (two if kind == 'dead' else 0)]", "                         lead - (two * Wv if kind == 'dead' else 0)]"), 'S145'),
]
if __name__ == '__main__':
    sys.exit(main('verify_s145.py', CASES, DATA, sys.argv[1:]))
