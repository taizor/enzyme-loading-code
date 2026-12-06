"""Negative tests of verify_s88.py (v2.23): damaged K/P and U certificates, wrong row orientation, wrong level-2 coefficients
or parity, a too strong T >= 4 bound, a too strong box bound, a wrong carrier bound, misclassified U parts, a missing row,
a witness with W rounded below W*.

    python3 review/tests/test_s88.py
"""
import gzip, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main
CERT = 'certificates/s88_cert.json.gz'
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


def kp_mult(d, fn):
    """the K/P certificates carry no multipliers (plain coefficient tests): insert a damaged one"""
    d['kp'][sorted(d['kp'])[0]]['cert'][0][1].append(fn([0, 1, 1]))


def u_mult(d):
    for k in sorted(d['u']):
        cv = d['u'][k]
        if cv['mode'] == 'base':
            for par in cv['cert']:
                for m in par:
                    if m:
                        m[0] = [m[0][0], -abs(m[0][1]) - 1, m[0][2]]
                        return


def first_key(d, part, mode):
    return [k for k in sorted(d[part]) if d[part][k]['mode'] == mode][0]


CASES = [
    ('K/P multiplier negative', [], gz(lambda d: kp_mult(d, lambda x: [x[0], -1, x[2]])), 'KP'),
    ('K/P multiplier denominator 0', [], gz(lambda d: kp_mult(d, lambda x: [x[0], x[1], 0])), 'KP'),
    ('U multiplier negative', [], gz(u_mult), 'UCERT'),
    ('open U part marked base', [], gz(lambda d: d['u'].__setitem__(first_key(d, 'u', 'open'), d['u'][first_key(d, 'u', 'base')])), 'UCERT'),
    ('certified U part marked open', [], gz(lambda d: d['u'].__setitem__(first_key(d, 'u', 'base'), {'mode': 'open'})), 'counts'),
    ('K/P row missing', [], gz(lambda d: d['kp'].pop(sorted(d['kp'])[0])), 'COVERAGE'),
    ('P row not mirrored', [], ver('verify_s88.py', "for row in (t[3:6], (t[6], t[8], t[7])):\n            if any(e != 0 for e in row):\n                KPk.add", "for row in (t[3:6], (t[6], t[7], t[8])):\n            if any(e != 0 for e in row):\n                KPk.add"), 'COVERAGE'),
    ('level-2 X without a [T even]', [], ver('verify_s88.py', "return (fa + 1) * f['Xp'] + (0 if todd else fa), (fa + 1) * f['Zp']", "return (fa + 1) * f['Xp'], (fa + 1) * f['Zp']"), 'LEVEL2'),
    ('level-2 parity of the sides exchanged', [], ver('verify_s88.py', "(fa + 1) * f['Pp'], 1 - todd", "(fa + 1) * f['Pp'], todd"), 'LEVEL2'),
    ('T >= 4 bound S0 >= 11', [], ver('verify_s88.py', "T4_S0, T4_S1 = 10, 5", "T4_S0, T4_S1 = 11, 5"), 'T4'),
    ('box bound m = Pi - 2', [], lib('deadparts.py', "    mbar = 2 * Pp - 2\n    return k1", "    mbar = Pp - 2\n    return k1"), 'KTERM: E statement'),
    ('carrier bound |a| <= n - 1', [], ver('verify_s88.py', "nn(1 + uN - aa, (uN,)) and nn(1 + uN + aa, (uN,)) and nn(1 + uN - bb", "nn(uN - aa, (uN,)) and nn(1 + uN + aa, (uN,)) and nn(1 + uN - bb"), 'KTERM: g <= n - 1'),
    ('witness with W rounded below W*', [], ver('verify_s88.py', "    z = Fr(math.ceil(r * 10 ** 6), 10 ** 6)\n    check(all(z * z - B_ * z - (B_ - D_) >= 0 and 2 * z >= B_ for B_, D_ in fms), 'UOPEN", "    z = Fr(math.floor(r * 10 ** 6), 10 ** 6)\n    check(all(z * z - B_ * z - (B_ - D_) >= 0 and 2 * z >= B_ for B_, D_ in fms), 'UOPEN"), 'UOPEN: z above'),
]

if __name__ == '__main__':
    sys.exit(main('verify_s88.py', CASES, DATA, sys.argv[1:]))
