"""Negative tests of verify_s137.py (v2.25): a lost generator, damaged multipliers (sign, denominator), a misread P row,
the K compensation dropped from the alive words, wrong parity of the cut pieces, damaged dead chains (initial condition,
stop tiers), a wrong carrier bound, a wrong d recursion, a wrong cut level.

    python3 review/tests/test_s137.py
"""
import gzip, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main, data
CERT = 'certificates/s137_cert.json.gz'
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


def first_mult(d, part, fn):
    for k in sorted(d):
        def walk(x):
            if isinstance(x, list) and x and isinstance(x[0], list) and len(x[0]) == 3 and all(isinstance(v, int) for v in x[0]):
                x[0] = fn(x[0]); return True
            return isinstance(x, list) and any(walk(y) for y in x)
        if d[k][part] is not None and walk(d[k][part]):
            return
    raise AssertionError('test setup: no multiplier')


def drop_last(d):
    # one of the 42 (a generator outside them does not touch S137: v2.25 classified sorted(g)[0] as an inappropriate test)
    d['types']['last']['generators'].remove('last-065')


CASES = [
    ('generator missing from the certificate file', [], gz(lambda d: d.pop(sorted(d)[0])), 'COVERAGE'),
    ('a last generator missing from the list', [], data('certificates/generator_cones.json', drop_last), 'COVERAGE'),
    ('(C1) multiplier negative', [], gz(lambda d: first_mult(d, 'c1', lambda m: [m[0], -m[1] - 1, m[2]])), 'UCERT'),
    ('(C1) multiplier denominator 0', [], gz(lambda d: first_mult(d, 'c1', lambda m: [m[0], m[1], 0])), 'UCERT'),
    ('dead multiplier negative', [], gz(lambda d: first_mult(d, 'dead', lambda m: [m[0], -m[1] - 1, m[2]])), 'DEAD'),
    ('P row read unmirrored', [], ver('verify_s137.py', "rows = [(sc, k1, k2) for sc, k1, k2 in [(v[3], v[4], v[5]), (v[6], v[8], v[7])]",
                                       "rows = [(sc, k1, k2) for sc, k1, k2 in [(v[3], v[4], v[5]), (v[6], v[7], v[8])]"), 'KP'),
    ('alive words without the K compensation', [], ver('verify_s137.py', "check(chk(sf - bnd + k1 - U.absp(sc),", "check(chk(sf - bnd - U.absp(sc),"), 'ALIVE'),
    ('cut pieces of the other parity', [], ver('verify_s137.py', "            pcs = U.pieces(-s1, -s2, X3, Z3, P3, todd)\n            check(len(rec['c1'][todd])",
                                                 "            pcs = U.pieces(-s1, -s2, X3, Z3, P3, 1 - todd)\n            check(len(rec['c1'][todd])"), 'UCERT'),
    # v2.25: '- fa m -> + fa m' at tau = 0 was not rejected; the true bound has slack >= 2 a m there (inappropriate test,
    # the damaged claim is still true); the two damages below are false and are rejected
    ('dead chain tau = 0 with one more M', [], lib('cut1.py', "- fa * mn) + fb * Mx)]", "- fa * mn) + (fb + 1) * Mx)]"), 'DEAD'),
    ('dead chain tau = 0 with initial value n_0 + 1', [], lib('cut1.py', "D.chain0(Lam0, 1 + U.N0, Es, Eo, Mx, mn)", "D.chain0(Lam0, 2 + U.N0, Es, Eo, Mx, mn)"), 'DEAD'),
    ('dead chain stop on L - 1 one tier too long', [], lib('cut1.py', "out.append(('tau=L-1', fb * st))", "out.append(('tau=L-1', (fb + 1) * st))"), 'DEAD'),
    ('dead chains of the tau region with + m', [], lib('cut1.py', "D.chain_tau(f2['Lam'], f2['nu'], st, D.E1, D.E2, Mx, mn) - fa2 * mn)", "D.chain_tau(f2['Lam'], f2['nu'], st, D.E1, D.E2, Mx, mn) + fa2 * mn)"), 'DEAD'),
    ('X at the cut without the L - 1 letter', [], lib('cut1.py', "X3 = (fb + 1) * X2 + (fb if todd else 0)", "X3 = (fb + 1) * X2 + (fb if not todd else 0)"), 'UCERT'),
    ('carrier step with W >= 2n', [], ver('verify_s137.py', "check(nn((3 * nv + Ws - nv + 1) * (1 + ee)", "check(nn((2 * nv + Ws - nv + 1) * (1 + ee)"), 'BOXE: carrier'),
    ('d recursion with the opposite sign', [], ver('verify_s137.py', "        d = (ns[i] + 1) * d + (-1) ** i", "        d = (ns[i] + 1) * d - (-1) ** i"), 'RULE'),
    ('entry bound W >= n (2 Pi + 1) claimed from 2 n Pi M', [], ver('verify_s137.py', "check(nn(3 * nv * Pv - 1 - nv * (2 * Pv + 1), (nm_, Pm))", "check(nn(2 * nv * Pv - 1 - nv * (2 * Pv + 1), (nm_, Pm))"), 'RULE'),
]

if __name__ == '__main__':
    sys.exit(main('verify_s137.py', CASES, DATA, sys.argv[1:]))
