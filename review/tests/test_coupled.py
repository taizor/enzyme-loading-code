"""Negative tests of verify_coupled.py (v2.22): lost tails and paths, wrong compensation signs, a dropped coupling component,
alive/dead misclassification, damaged Bellman initial condition and stop tier, damaged certificates (signs, denominators),
wrong forms, missing threshold forms, parity mistakes.

    python3 review/tests/test_coupled.py
"""
import gzip, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main
CERT = 'certificates/coupled_cert.json.gz'
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json', 'certificates/u_parts_cert.json.gz', CERT]


def gz(fn):
    def f(T):
        p = os.path.join(T, CERT)
        d = json.load(gzip.open(p, 'rt'))
        fn(d)
        with gzip.open(p, 'wt') as fh:
            json.dump(d, fh)
        return None
    return f


def dead_mult(d, fn):
    for ku in sorted(d['dead']):
        for part in ('tau0', 'tau1'):
            cv = d['dead'][ku][part]
            lists = cv['cert'] if cv['dom'] == 0 else cv['cert'][0]
            for par in lists:
                for m in par:
                    if m:
                        m[0] = fn(m[0])
                        return


CASES = [
    ('tail missing from the certificate file', [], gz(lambda d: d['tails'].pop(sorted(d['tails'])[0])), 'CERT: 48 tails'),
    ('dead multiplier negative', [], gz(lambda d: dead_mult(d, lambda x: [x[0], -abs(x[1]) - 1, x[2]])), 'DEADCERT'),
    ('dead multiplier denominator 0', [], gz(lambda d: dead_mult(d, lambda x: [x[0], x[1], 0])), 'DEADCERT'),
    ('dead multiplier index out of range', [], gz(lambda d: dead_mult(d, lambda x: [10 ** 6, x[1], x[2]])), 'DEADCERT'),
    ('K compensation with the wrong sign', [], ver('verify_coupled.py', "check_list(sf - bnd + E - U.absp(sc)", "check_list(sf - bnd - E - U.absp(sc)"), 'ALIVE'),
    ('P row with the lead q_1 in place of q_2', [], ver('verify_coupled.py', "('P', (v[6], v[8], v[7]))):\n                if not U.nonneg(k1):\n                    return False\n                E = D.alive_E", "('P', (v[6], v[7], v[8]))):\n                if not U.nonneg(k1):\n                    return False\n                E = D.alive_E"), 'ALIVE'),
    ('coupling component |k_2| dropped', [], lib('deadparts.py', "return k1 * (fW - mbar - 1) - k2abs * (mbar + 1)", "return k1 * (fW - mbar - 1)"), 'KTERM: E statement'),
    ('box bound m = Pi\' - 2', [], lib('deadparts.py', "    mbar = 2 * Pp - 2\n    return k1", "    mbar = Pp - 2\n    return k1"), 'KTERM: E statement'),
    ('a K-alive first letter classified dead', [], ver('verify_coupled.py', "if f == 1 and Kz and Pz:", "if f == 1 and Pz:"), 'CLASS'),
    ('Bellman initial condition n_0 - 1', [], lib('deadparts.py', "return Lam * n0 * (M - m) + Es * M - Eo * m", "return Lam * (n0 - 1) * (M - m) + Es * M - Eo * m"), 'DEAD: chain statement tau = 0'),
    ('chain with + M on the wrong parity', [], lib('deadparts.py', "return Lam * nu * stop + Es * M - Eo * m", "return Lam * nu * stop + Eo * M - Es * m"), 'DEAD: chain statement tau >= 1'),
    ('stop bounds with the sides exchanged', [], lib('deadparts.py', "even_prev = bool(tauodd)", "even_prev = not bool(tauodd)"), 'DEAD: stop bounds'),
    ('d_tau without the parity term', [], lib('deadparts.py', "dt = R0 + (1 if tauodd else 0)", "dt = R0"), 'REGION: beta_tau from the rule'),
    ('Q_tau missing', [], lib('deadparts.py', "f['G'] = f['G'] + [z * z - bt * (z + 1) + dlt, z - bt,", "f['G'] = f['G'] + [z - bt,"), 'REGION: tau constraints'),
    ('threshold z >= beta_(L-1) dropped', [], lib('deadparts.py', "    z = bL1 + w\n    G = [", "    z = w\n    G = ["), 'REGION: cut forms'),
    ('segment parity sums exchanged', [], lib('deadparts.py', "Eodd, Eeven = (E1, E2) if todd else (E2, E1)", "Eodd, Eeven = (E2, E1) if todd else (E1, E2)"), 'REGION: S0, S1 by grouping'),
    ('generation path lost', [], gz(lambda d: d['tails'][sorted(d['tails'])[0]].__setitem__('paths', [])), 'COVERAGE: every generation path'),
]

if __name__ == '__main__':
    sys.exit(main('verify_coupled.py', CASES, DATA, sys.argv[1:]))
