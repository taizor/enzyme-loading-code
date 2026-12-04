"""Negative tests of verify_transport.py (v2.14). Each case damages one definition (tests/dmg.py: the damaged line must be
executed) and requires a VerificationError with the expected message.

    python3 review/tests/test_transport.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json']
NONE = []
CASES = [
    ('K block with the U offsets (transport sign)', NONE,
     lib('transport.py', "return (g, v2, -v1) if block == 'U' else (g, -v1, v2)", "return (g, v2, -v1) if block == 'U' else (g, v1, -v2)"), 'S127'),
    ('a carrier missing from the carrier list', NONE,
     lib('transport.py', "CARRIERS = ('C0:10/00', 'C0:10/01')", "CARRIERS = ('C0:10/00',)"), 'carrier'),
    ('X recursion with the parity reversed', NONE,
     lib('transport.py', "return (n + 1) * X + (n if par1 == 1 else 0)", "return (n + 1) * X + (n if par1 == 0 else 0)"), ''),
    ('start box for j even enlarged on the wrong side', NONE,
     ver('verify_transport.py', "    sl_, sh_ = (-D, 0) if b == 'U' else (0, -D)", "    sl_, sh_ = (0, -D) if b == 'U' else (-D, 0)"), 'BASE'),
    ('extra 2 claimed on the D X side', NONE,
     ver('verify_transport.py', "        check(T.nonneg(m - DEF - 1), f'DXPLUS: {b} {nm} parity {par}: extra 1 on the D X side')",
         "        check(T.nonneg(m - DEF - 2), f'DXPLUS: {b} {nm} parity {par}: extra 1 on the D X side')"), 'DXPLUS'),
    ('S125 domain: M_j >= 3 only', NONE,
     ver('verify_transport.py', "nj, nL, Mj = 1 + aa, 1 + ll, 4 + mm", "nj, nL, Mj = 1 + aa, 1 + ll, 3 + mm"), 'S125 domain'),
    ('S125 with W + 1 >= 4 n X only', NONE,
     ver('verify_transport.py', "SUBW = {n: 1 + Nw, X: 2 + Yw, Wn: 8 * (1 + Nw) * (2 + Yw) - 1 + ww}", "SUBW = {n: 1 + Nw, X: 2 + Yw, Wn: 4 * (1 + Nw) * (2 + Yw) - 1 + ww}"), 'S125'),
    ('kind (d) shrink with the room on the odd tier counted twice', NONE,
     ver('verify_transport.py', "    Fn = (n + 1) * F + (2 * n if par1 == 1 else 0)", "    Fn = (n + 1) * F + (4 * n if par1 == 1 else 0)"), 'kind (d) shrink'),
]

if __name__ == '__main__':
    sys.exit(main('verify_transport.py', CASES, DATA, sys.argv[1:]))
