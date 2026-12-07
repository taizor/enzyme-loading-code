"""Negative tests of verify_s139.py (v2.25): a lost pair or generator, damaged multipliers, a wrong Lemma S93 map, a weaker
sided bound, a start ratio off its row line or outside F_0, a dead chain without its stop factor, the C1/FC offset dropped,
the tau = 0 chain for a start with a KP row only, a KP source with a too large lead, a wrong carrier bound, a missed split.

    python3 review/tests/test_s139.py
"""
import gzip, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main, data
CERT = 'certificates/s139_cert.json.gz'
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
    for k in sorted(d[part]):
        def walk(x):
            if isinstance(x, list) and x and isinstance(x[0], list) and len(x[0]) == 3 and all(isinstance(v, int) for v in x[0]):
                x[0] = fn(x[0]); return True
            if isinstance(x, dict):
                return any(walk(x[kk]) for kk in sorted(x))
            return isinstance(x, list) and any(walk(y) for y in x)
        if walk(d[part][k]):
            return
    raise AssertionError('test setup: no multiplier')


def drop_last(d):
    d['types']['last']['generators'].remove('last-175')


CASES = [
    ('special pair missing', [], gz(lambda d: d['sp'].pop(sorted(d['sp'])[0])), 'COVERAGE'),
    ('a special generator missing from the list', [], data('certificates/generator_cones.json', drop_last), 'COVERAGE'),
    ('dead multiplier negative', [], gz(lambda d: first_mult(d, 'sp', lambda m: [m[0], -m[1] - 1, m[2]])), 'SPECIAL'),
    ('Step 1 multiplier denominator 0', [], gz(lambda d: first_mult(d, 's1', lambda m: [m[0], m[1], 0])), 'STEP1'),
    ('C0 keeps KP with W + g', [], ver('verify_s139.py', "exp[6:9] = [-x[6], -x[7], sp.expand((W - g) * x[8]", "exp[6:9] = [-x[6], -x[7], sp.expand((W + g) * x[8]"), 'PROJ'),
    ('sided step with Z_t one smaller', [], ver('verify_s139.py', "Zn = (nS + 1) * Zv + (0 if todd else nS)\n    check(nn(Zn - 1", "Zn = (nS + 1) * Zv + (0 if todd else nS) - 1\n    check(nn(Zn - 1"), 'SIDED'),
    ('start ratio off its line', [], ver('verify_s139.py', "'first-013': (1 - n0, n0)", "'first-013': (2 - n0, n0)"), 'STARTS'),
    ('start ratio outside F_0', [], ver('verify_s139.py', "'first-021': {'KU': (-n0, n0 + 1), 'PU': (1, 0)}", "'first-021': {'KU': (-n0 - 1, n0 + 1 + n0 + 1), 'PU': (1, 0)}"), 'STARTS'),
    ('no split for first-017', [], ver('verify_s139.py', "check(all(isinstance(RATIO[s], dict) == (s in L2.SPLIT) for s in RATIO)", "check(all(isinstance(RATIO[s], dict) == (s in L2.SPLIT + ('first-027',)) for s in RATIO)"), 'STARTS: the split'),
    # v2.25: 'fb * st -> st' (without n_{L-1}) was not rejected: it lowers the bound (inappropriate test); one tier too long:
    ('dead stop on L - 1 one tier too long', [], lib('lev2.py', "out.append(('tau=L-1', fb * st))", "out.append(('tau=L-1', (fb + 1) * st))"), 'SPECIAL'),
    ('C1/FC offset dropped from the stops', [], lib('lev2.py', "        out += [x + o for x in out]", "        out += [x for x in out]"), 'DEAD2'),
    ('ratio -1 carrier compared with the chain only', [], ver('verify_s139.py', "check(any(nn(st - (lin + mxv - bS), VD) for st in stop), f'DEAD2: carrier {nm} (ratio -1), stop case')",
                                                              "check(nn((nS + 1) * (mxv - bS) + nS * mxm - (lin + mxv - bS), VD), f'DEAD2: carrier {nm} (ratio -1), stop case')"), 'DEAD2'),
    # v2.25: first not rejected (verifier defect: the FC/C1 source bounds were not compared with the leads); fixed in STARTS
    ('KP source bound twice the lead', [], lib('lev2.py', "        out.append(('FC', st['KU'][0]))", "        out.append(('FC', 2 * st['KU'][0]))"), 'STARTS: source bound'),
    # v2.25: 'W >= 2n' was not rejected: the carriers need only W >= 2n (true claim, inappropriate test); W >= 2n - 1 is false
    ('carrier bound W >= 2n - 1', [], ver('verify_s139.py', "check(all(nn(sp.expand((3 * n - g - s1 * a - s2 * b - 1)", "check(all(nn(sp.expand((2 * n - 1 - g - s1 * a - s2 * b - 1)"), 'ALIVEKP'),
    ('entry bound at s = L - 1 from Pi >= 2', [], ver('verify_s139.py', "check(nn(3 * nS * (4 + Pq) * (1 + Mq) - 1 - (2 * nS * (4 + Pq) + 2)", "check(nn(3 * nS * (2 + Pq) * (1 + Mq) - 1 - (2 * nS * (2 + Pq) + 2)"), 'ALIVEKP'),
    ('a KP generator lost', [], gz(lambda d: d['kp'].pop(sorted(d['kp'])[0])), 'KPPART'),
]

if __name__ == '__main__':
    sys.exit(main('verify_s139.py', CASES, DATA, sys.argv[1:]))
