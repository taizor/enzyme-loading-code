"""Negative tests of verify_rise2.py (v2.20): each damage states a false bound, drops part of a set, or changes a formula.
Class A (not used): the K box also holds for W + 1 >= 3 Pi; with z >= 2 kappa (a + 1) + b c the bound Pi' <= z/(kappa (a + 1))
suffices for every K/P row (the refinement is needed only on the base domain z >= 2 kappa (a + 1)).

    python3 review/tests/test_rise2.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json']
CASES = [
    ('S89 with d_{L-1} >= 0', [], ver('verify_rise2.py', "av, bv, cv, Pp, dv = 1 + A_, 1 + B_, 1 + C_, 2 + P_, 1 + D_", "av, bv, cv, Pp, dv = 1 + A_, 1 + B_, 1 + C_, 2 + P_, D_"), 'S89'),
    ('KP domain without the b c refinement', [], ver('verify_rise2.py', "fz = 2 * Ka + fb * fc + fw\nfW = fz - 1\nzp = fz - fb * fc", "fz = 2 * Ka + fw\nfW = fz - 1\nzp = fz"), 'KP'),
    ('theta with W^2 in place of W^3', [], ver('verify_rise2.py', "TH = Ka * Ka * fW ** 3 ", "TH = Ka * Ka * fW ** 2 "), 'KP'),
    ('beta_L with an extra 1', [], ver('verify_rise2.py', "betaL = G * h_ + c * (2 * ep + b + 2)", "betaL = G * h_ + c * (2 * ep + b + 2) + 1"), 'S90: beta_L'),
    ('tail V with C0:10/00', [], ver('verify_rise2.py', "(SL['C0:10/01'][4].subs(n, b) * col)", "(SL['C0:10/00'][4].subs(n, b) * col)"), 'S90: U part'),
    ('support claim with p >= x', [], ver('verify_rise2.py', "        p = 2 * xv + mm; q = p - (xv - zv2) - pq", "        p = xv + mm; q = p - (xv - zv2) - pq"), 'SUPPORT'),
    ('a last column dropped', [], ver('verify_rise2.py', "Cl = dict(K.last_cols(db, set(gc['types']['last']['generators'])))", "Cl = dict(list(K.last_cols(db, set(gc['types']['last']['generators'])))[1:])"), 'letter sets'),
    ('K box at W + 1 >= 2 Pi', [], ver('verify_rise2.py', "W6 = 6 * Pi6 - 1 + w", "W6 = 2 * Pi6 - 1 + w"), 'KBOX6'),
]

if __name__ == '__main__':
    sys.exit(main('verify_rise2.py', CASES, DATA, sys.argv[1:]))
