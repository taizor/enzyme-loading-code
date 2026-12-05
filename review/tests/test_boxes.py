"""Negative tests of verify_boxes.py (v2.18): each damage states a false bound or structure and must be rejected.
Class A (not used): W + 1 >= 6 Pi in place of 8 Pi still gives every bound.

    python3 review/tests/test_boxes.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main
DATA = ['research/TIER_LETTER_DATABASE.json']
CASES = [
    ('theta <= 2 Pi/W claimed', [], ver('verify_boxes.py', "le(theta, 3 * Pi / Wm, 'CONST: theta <= 3 Pi/W')", "le(theta, 2 * Pi / Wm, 'CONST: theta <= 3 Pi/W')"), 'CONST: theta'),
    ('gamma <= 1/W claimed', [], ver('verify_boxes.py', "le(gamma, sp.Rational(2) / Wm, 'CONST: gamma <= 2/W')", "le(gamma, sp.Rational(1) / Wm, 'CONST: gamma <= 2/W')"), 'CONST: gamma'),
    ('W + 1 >= 4 Pi instead of 8 Pi', [], ver('verify_boxes.py', "Wv = 8 * Pi - 1 + w", "Wv = 4 * Pi - 1 + w"), 'CONST'),
    ('U ratio bound 2 Pi - 3', [], ver('verify_boxes.py', "        e = 2 * (n + 1) * (1 + up) - 2 - absval(g)", "        e = 2 * (n + 1) * (1 + up) - 3 - absval(g)"), 'UBOUND'),
    ('C0 block with W - g + 1', [], ver('verify_boxes.py', "        Cb = sp.Matrix([[-1, -a, -b], [0, W - g, 0], [0, 0, W - g]])", "        Cb = sp.Matrix([[-1, -a, -b], [0, W - g + 1, 0], [0, 0, W - g]])"), 'STRUCT: C0 block'),
    ('C1 entry without W', [], ver('verify_boxes.py', "UK == sp.Matrix([[1, W + a, b], [0, g, 0], [0, 0, g]])", "UK == sp.Matrix([[1, a, b], [0, g, 0], [0, 0, g]])"), 'STRUCT: C1 block'),
    ('only P >= 2 (j = L - 2)', [], ver('verify_boxes.py', "check(nonneg((cL + 1) * (4 + pP) * nj * Xv - 8 * Piv,", "check(nonneg((cL + 1) * (2 + pP) * nj * Xv - 8 * Piv,"), 'REGIONS: W + 1 >= 8'),
    ('FC exit without W', [], ver('verify_boxes.py', "ex = {'FC': (sp.Matrix([[1, 0, W + b], [0, 1, -a], [0, 0, g]]), Z3)", "ex = {'FC': (sp.Matrix([[1, 0, b], [0, 1, -a], [0, 0, g]]), Z3)"), 'GEN: exit'),
    ('KP part with W - g + 1', [], ver('verify_boxes.py', "    kp = sp.Matrix([[-1, 0, -b], [0, -1, a], [0, 0, W - g]]) if kind == 'C0' else Z3", "    kp = sp.Matrix([[-1, 0, -b], [0, -1, a], [0, 0, W - g + 1]]) if kind == 'C0' else Z3"), 'GEN: KP part'),
]

if __name__ == '__main__':
    sys.exit(main('verify_boxes.py', CASES, DATA, sys.argv[1:]))
