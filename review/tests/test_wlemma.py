"""Negative tests of verify_wlemma.py (v2.15), through tests/dmg.py. (Class A, not used: the bound of the tiers before h
may be raised to 3 n_h in the charts of n_h >= 3 without breaking the tests; the first-largest choice matters for n_h <= 2.)

    python3 review/tests/test_wlemma.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main
DATA = []
CASES = [
    ('even-length free segments without the START bounds', [],
     lib('wlemma.py', "            return [('free1',) + orient(2 + S + T, 1 + T)]", "            return [('free1',) + orient(1 + S + T, T)]"), 'region'),
    ('region B tested up to n_L = n_x + 3', [],
     ver('verify_wlemma.py', "        for c in (2 + 0 * one, nx - 1):", "        for c in (2 + 0 * one, nx + 3):"), 'region B'),
    ('R with 2 (n_j + 2) X_{j-1}', [],
     lib('wlemma.py', "        return (self.c + 1) * Zp + 2 * (rj['n'] + 1) * rj['Xm1']", "        return (self.c + 1) * Zp + 2 * (rj['n'] + 2) * rj['Xm1']"), ''),
]

if __name__ == '__main__':
    sys.exit(main('verify_wlemma.py', CASES, DATA, sys.argv[1:]))
