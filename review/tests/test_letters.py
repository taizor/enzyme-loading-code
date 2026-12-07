"""Negative tests of verify_letters.py (v2.26): wrong carrier block, wrong entry position, wrong mirror permutation, a C1 letter
counted as X, a wrong level-2 carrier block, a missing background letter.

    python3 review/tests/test_letters.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main
DATA = ['research/TIER_LETTER_DATABASE.json']
CASES = [
    ('C0 carrier with W + g', [], ver('verify_letters.py', "KK = sp.Matrix([[-1, -a, -b], [0, W - g, 0], [0, 0, W - g]])", "KK = sp.Matrix([[-1, -a, -b], [0, W + g, 0], [0, 0, W - g]])"), 'LEVEL1'),
    ('C1 entry in the (f, d_2) position', [], ver('verify_letters.py', "        E = sp.zeros(3, 3); E[0, 1] = W\n        want[(0, 1)] = UU + E", "        E = sp.zeros(3, 3); E[0, 2] = W\n        want[(0, 1)] = UU + E"), 'LEVEL1'),
    ('mirror without the U exchange', [], ver('verify_letters.py', "perm = [0, 2, 1, 6, 8, 7, 3, 5, 4]", "perm = [0, 1, 2, 6, 8, 7, 3, 5, 4]"), 'MIRROR'),
    ('mirror with d_1 <-> q_1', [], ver('verify_letters.py', "perm = [0, 2, 1, 6, 8, 7, 3, 5, 4]", "perm = [0, 2, 1, 6, 7, 8, 3, 4, 5]"), 'MIRROR'),
    ('level-2 carrier KP block with +a', [], ver('verify_letters.py', "w2[(2, 2)] = sp.Matrix([[-1, 0, -b], [0, -1, a], [0, 0, W - g]])", "w2[(2, 2)] = sp.Matrix([[-1, 0, -b], [0, -1, -a], [0, 0, W - g]])"), 'LEVEL2'),
    ('C1 counted as X', [], ver('verify_letters.py', "    kd = 'X' if nm.startswith(('X', 'uT')) else nm.split(':')[0]\n    check(kd in kinds", "    kd = 'X' if nm.startswith(('X', 'uT', 'C1')) else nm.split(':')[0]\n    check(kd in kinds"), 'LEVEL1'),
    ('background letter (-(n+1), -n, -n)', [], ver('verify_letters.py', "(sp.expand(-(n + 1)), sp.expand(-n), 0) in bg", "(sp.expand(-(n + 1)), sp.expand(-n), sp.expand(-n)) in bg"), 'LEVEL1: the background'),
]
if __name__ == '__main__':
    sys.exit(main('verify_letters.py', CASES, DATA, sys.argv[1:]))
