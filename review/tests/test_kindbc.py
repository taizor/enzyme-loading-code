"""Negative tests of verify_kindbc.py (v2.17), through tests/dmg.py.

    python3 review/tests/test_kindbc.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json']
CASES = [
    ('a kind (b) column dropped', [],
     lib('kindbc.py', "            out.append((ci, cv))\n    return out", "            out.append((ci, cv)) if (kind == 'c' or len(out) < 16) else None\n    return out"), 'COLUMNS'),
    ('interval ends exchanged', [],
     lib('kindbc.py', "    end = lo_end + sh if low else hi_end - sh", "    end = hi_end - sh if low else lo_end + sh"), 'VALUE-C'),
    ('kind (b) without the shrink of Lemma S128', [],
     lib('kindbc.py', "        sh = (DW * W1 * (q['Xsm1'] - 1) - W1 * W1) * q['Q2']", "        sh = 0 * W1"), 'KIND-B'),
    ('kind (c) shrink 2 D (X - 1) also for n_f = 1', [],
     lib('kindbc.py', "        sh = k * DW * W1 * (q['Xsm1'] - 1) * q['Q2']", "        sh = 2 * DW * W1 * (q['Xsm1'] - 1) * q['Q2']"), 'VALUE-C'),
    ('kind (c) charts without the doubling for n_f >= 2', [],
     lib('kindbc.py', "        if L['nf'] == 'two':\n            A['R'] = A['R']", "        if False:\n            A['R'] = A['R']"), 'CHARTS-C: R_c'),
    ('kind (c) charts with Delta of kind (d)', [],
     lib('kindbc.py', "        A['e3'] = 0 * A['e3']", "        A['e3'] = A['e3']"), 'CHARTS-C: R_c and e3'),
    ('case H without the range 2 <= n_f <= n_h', [],
     lib('kindbc.py', "            if MODE != 'm1':\n                yield dict(L, nf='two')", "            if False:\n                yield dict(L, nf='two')"), 'CHARTS-C: layouts'),
    ('configurations without S2 empty for T even', [],
     lib('kindbc.py', "([dict(cf, s2='empty')] if not cf['sodd'] else [])", "[]"), 'COVER'),
]

if __name__ == '__main__':
    sys.exit(main('verify_kindbc.py', CASES, DATA, sys.argv[1:]))
