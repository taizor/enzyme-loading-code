"""Negative tests of verify_charts.py (v2.15), through tests/dmg.py.

    python3 review/tests/test_charts.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main
DATA = []
CASES = [
    ('cone bound 2m e - g >= 1 claimed', [],
     ver('verify_charts.py', "        return [a - 1, b - 2, (2 * m + 1) * b - a - 1, 2 * m * a - b]", "        return [a - 1, b - 2, (2 * m + 1) * b - a - 1, 2 * m * a - b - 1]"), 'SEG'),
    ('cone with 2m - 1 in place of 2m + 1', [],
     ver('verify_charts.py', "        return [a - 1, b - 2, (2 * m + 1) * b - a - 1, 2 * m * a - b]", "        return [a - 1, b - 2, (2 * m - 1) * b - a - 1, 2 * m * a - b]"), 'SEG'),
    ('appending a tier with the parity reversed', [],
     ver('verify_charts.py', "    return ((n + 1) * e + n, (n + 1) * g) if odd else ((n + 1) * e, (n + 1) * g + n)",
         "    return ((n + 1) * e + n, (n + 1) * g) if not odd else ((n + 1) * e, (n + 1) * g + n)"), ''),
    ('prefix D >= 3 claimed', [],
     ver('verify_charts.py', "    check(nonneg(Dn - 2, (nn, Dd)), 'PREFIX: D >= 2 is kept')", "    check(nonneg(Dn - 3, (nn, Dd)), 'PREFIX: D >= 2 is kept')"), 'PREFIX'),
]

if __name__ == '__main__':
    sys.exit(main('verify_charts.py', CASES, DATA, sys.argv[1:]))
