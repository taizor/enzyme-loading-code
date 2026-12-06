"""Negative tests of verify_uparts.py (v2.21): false bounds, damaged certificates, wrong forms, parity and sign mistakes,
coupled/certified confusion, a missing U part.

    python3 review/tests/test_uparts.py
"""
import gzip, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main
CERT = 'certificates/u_parts_cert.json.gz'
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json', CERT]


def gz(fn):
    def f(T):
        p = os.path.join(T, CERT)
        d = json.load(gzip.open(p, 'rt'))
        fn(d)
        with gzip.open(p, 'wt') as fh:
            json.dump(d, fh)
        return None
    return f


def first(d, kind):
    for k in sorted(d):
        v = d[k]
        if kind == 'base' and isinstance(v, dict) and any(m for par in v['cert'] for m in par):
            return k
        if v == kind:
            return k


def mult(d, fn):
    k = first(d, 'base')
    for par in d[k]['cert']:
        for m in par:
            if m:
                m[0] = fn(m[0])
                return


CASES = [
    ('negative multiplier', [], gz(lambda d: mult(d, lambda x: [x[0], -x[1] if x[1] else -1, x[2]])), 'CERT: U part'),
    ('zero denominator', [], gz(lambda d: mult(d, lambda x: [x[0], x[1], 0])), 'CERT: U part'),
    ('multiplier index out of range', [], gz(lambda d: mult(d, lambda x: [10 ** 6, x[1], x[2]])), 'CERT: U part'),
    ('missing U part', [], gz(lambda d: d.pop(first(d, 'crude'))), 'CERT: the certificate file covers'),
    ('coupled part marked crude', [], gz(lambda d: d.__setitem__(first(d, 'open'), 'crude')), 'CERT: U part'),
    ('certified part marked open', [], gz(lambda d: d.__setitem__(first(d, 'crude'), 'open')), 'COUPLED: no witness'),
    ('mixed-sign side with the parity swapped', [], lib('uparts.py', "larger = (cb > 0) if par == 0 else not (cb > 0)", "larger = (cb > 0) if par == 1 else not (cb > 0)"), 'PIECES: bound'),
    ('same-sign side always the smaller (false, tighter bound)', [], lib('uparts.py', "larger = (s1 > 0) if par == 0 else not (s1 > 0)", "larger = False"), 'PIECES: bound'),
    ('same-sign bound without the diagonal term', [], lib('uparts.py', "bnd = (M - m) * (Xp if larger else Xp - 1) + m * (Pp - 1)", "bnd = (M - m) * (Xp if larger else Xp - 1)"), 'PIECES: bound'),
    ('statement with the diagonal bound Pi - 2 (cross-check)', [], ver('verify_uparts.py', "return (Mx - mn) * (X if larger else X - 1) + mn * (Pi - 1)", "return (Mx - mn) * (X if larger else X - 1) + mn * (Pi - 2)"), 'PIECES'),
    ('diagonal bound Pi - 2', [], ver('verify_uparts.py', "check(all(nnp(1 + A0 - v_, (A0,)) for v_ in vals)", "check(all(nnp(A0 - v_, (A0,)) for v_ in vals)"), 'DIAG base'),
    ('beta_0 with the parity sums exchanged', [], lib('uparts.py', "Spar, Soth = (S0, S1) if todd else (S1, S0)", "Spar, Soth = (S1, S0) if todd else (S0, S1)"), 'REGION: beta_0'),
    ('d_(L-2) without the parity term', [], lib('uparts.py', "d2 = S0 + (0 if todd else 1)", "d2 = S0"), 'REGION: beta_(L-2)'),
    ('odd last form with 2 e in place of 2 e + 1', [], lib('uparts.py', "bL = (fc + 1) * (fb + 1) * ((fa + 1) * Zp + fa) + fc * (2 * e + 1)", "bL = (fc + 1) * (fb + 1) * ((fa + 1) * Zp + fa) + fc * (2 * e)"), 'REGION: last form'),
    ('a single generator letter dropped', [], ver('verify_uparts.py', "GEN1 = {nm for nm, v in SL.items() if v[5] in MG}", "GEN1 = set(sorted(nm for nm, v in SL.items() if v[5] in MG)[1:])"), 'letter sets'),
    ('coupled witness with W rounded below W*', [], ver('verify_uparts.py', "z = Fr(math.ceil(r * 10 ** 6), 10 ** 6)", "z = Fr(math.floor(r * 10 ** 6), 10 ** 6)"), 'COUPLED: z above the largest roots'),
    ('Q_(L-1) without delta', [], lib('uparts.py', "G = [z * z - bL1 * (z + 1) + dL1,", "G = [z * z - bL1 * z + dL1,"), 'REGION: constraints'),
]

if __name__ == '__main__':
    sys.exit(main('verify_uparts.py', CASES, DATA, sys.argv[1:]))
