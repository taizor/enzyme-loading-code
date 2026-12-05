"""Negative tests of verify_nonexit.py (v2.16), through tests/dmg.py.

Class A (not used: the damage is not detectable because the condition never binds): dropping MONO (2 M - R + Y + Delta >= 0)
or M >= Y from the search of lib/d1g.tests changes no leaf; the verifier re-checks both at every leaf anyway.
v2.17: branching on a barycentric parameter is rejected by the structural check (STRUCTURE) before any search (v2.16 left
this case out: the leaf re-check also rejects it, but only after the damaged search has split u_b to depth 10 everywhere).

    python3 review/tests/test_nonexit.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json']
CASES = [
    # missing nonlinear terms
    ('G without the Y w term', [],
     ver('verify_nonexit.py', "    Gf = lambda w: Y ** 2 + Y * w + (R + w) * (w + Dl)", "    Gf = lambda w: Y ** 2 + (R + w) * (w + Dl)"), 'VALUE: V W1'),
    ('search G2 without the K X_j term', [],
     lib('d1g.py', "    G2 = T * Y * Y + T * Y * w + T * M * w + M * Dl - 2 * K * Xj", "    G2 = T * Y * Y + T * Y * w + T * M * w + M * Dl"), 'REGIONS: leaf'),
    # barycentric conditions
    ('one-tier numerator 1 + u (bound + 1)', [],
     lib('d1g.py', "        return orient(1 + u * bound, 0 * one, start_odd)", "        return orient(1 + u * (bound + 1), 0 * one, start_odd)"), 'CHARTS: one'),
    ('homogenization without q(0) u', [],
     lib('d1g.py', "        q = q.compose(*gens) + q.compose(*zero) * u", "        q = q.compose(*gens)"), 'CHARTS: homogenization'),
    ('branching on the barycentric parameter of n_s', [],
     lib('d1g.py', "INTEGER_VARS = ('B', 'C',", "INTEGER_VARS = ('ub', 'B', 'C',"), 'STRUCTURE'),
    # normalization of the atoms and validity of the lower bound M
    ('Y with n_j instead of n_j + 1', [],
     lib('d1g.py', "    return {'Y': 2 * (tj['n'] + 1) * tj['Xm1'],", "    return {'Y': 2 * tj['n'] * tj['Xm1'],"), 'REGRESS: chart atoms'),
    ('last form for even T raised by 2 (not a lower bound)', [],
     lib('d1g.py', "        forms['L'] = P.c * P.XL + P.c - 1 + (", "        forms['L'] = P.c * P.XL + P.c + 1 + ("), 'THRESHOLD: lower-bound forms'),
    # denominators (powers of tau)
    ('Delta with c + 1 instead of c + tau', [],
     ver('verify_nonexit.py', "    Dt = (ct + tt) * eps * Qt if lodd else 2 * (ct + tt) * et", "    Dt = (ct + 1) * eps * Qt if lodd else 2 * (ct + 1) * et"), 'CHARTS: scaled test'),
    ('search without the factor tau', [],
     lib('d1g.py', "    if damage == 'tau':\n        T = 1 + 0 * T", "    if True:\n        T = 1 + 0 * T"), 'REGIONS'),
    # missing regions
    ('region B without case H for n_h >= 3', [],
     lib('d1g.py', "                            if REG == 'B' and case == 'H' and MODE != 'm3':", "                            if REG == 'B' and case == 'H':"), 'COVERAGE: layouts'),
    ('kappa bound 2 (P - 1) rho halved in the model', [],
     ver('verify_nonexit.py', "    kap = 2 * (q['P'] - 1) * rW\n    XL = q['XL']\n    if cf['lodd']:\n        An, Bn = DW * W1 * XL + kap",
         "    kap = (q['P'] - 1) * rW\n    XL = q['XL']\n    if cf['lodd']:\n        An, Bn = DW * W1 * XL + kap"), 'VALUE-MODEL'),
    # wrong threshold comparisons
    ('case S with n_s >= n_h + 2', [],
     lib('d1g.py', "            lo = m + 1\n        gens[IX['b']] = lo + g['B']", "            lo = m + 2\n        gens[IX['b']] = lo + g['B']"), 'THRESHOLD: n_s range'),
    ('region B only up to c = n_x - 2', [],
     lib('d1g.py', "        groups.append(([IX['c']], (2 + g['uc'] * (nx - 1),), g['uc']))", "        groups.append(([IX['c']], (2 + g['uc'] * (nx - 2),), g['uc']))"), 'THRESHOLD: region B'),
]

if __name__ == '__main__':
    sys.exit(main('verify_nonexit.py', CASES, DATA, sys.argv[1:]))
