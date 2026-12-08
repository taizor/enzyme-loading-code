"""Negative tests of verify_extbound.py (v2.27): a stronger bound (+4), the chain of the other parity, a wrong tight case,
a wrong minimum, the cross-check with n_L + 1.

    python3 review/tests/test_extbound.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main
DATA = []
CASES = [
    # v2.27: '+ 3' is not rejected: the slack is at least 1 (even T), so beta_L >= n_L X + 3 is true (inappropriate test)
    ('bound n_L X + 4', [], ver('verify_extbound.py', "    F = f['beta']['L'] - base[2] * X3 - 2\n", "    F = f['beta']['L'] - base[2] * X3 - 4\n"), 'REGION'),
    ('chain of the other parity', [], ver('verify_extbound.py', "    _, (X3, Z3, P3) = C1.levels(f, base[0], base[1], todd)\n    k =", "    _, (X3, Z3, P3) = C1.levels(f, base[0], base[1], 1 - todd)\n    k ="), 'REGION'),
    ('tight case with + 3', [], ver('verify_extbound.py', "check(abs(bL - (3 * X + 2)) < 1e-9", "check(abs(bL - (3 * X + 3)) < 1e-9"), 'TIGHT'),
    ('minimum 2 for even T', [], ver('verify_extbound.py', "check(U.nonneg(F - (1 if todd == 0 else 4))", "check(U.nonneg(F - (2 if todd == 0 else 4))"), 'REGION: the minimum'),
    ('cross-check with (n_L + 1) X', [], ver('verify_extbound.py', "worst = min(worst, wst + 1 - (ns[-1] * X1 + 2))", "worst = min(worst, wst + 1 - ((ns[-1] + 1) * X1 + 2))"), 'CROSS'),
]
if __name__ == '__main__':
    sys.exit(main('verify_extbound.py', CASES, DATA, sys.argv[1:]))
