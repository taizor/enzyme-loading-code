"""Negative tests of verify_core_t1.py (P145 / Proposition S123 (C1), v2.11).

    python3 review/tests/test_core_t1.py

Each case copies the verifier, review/lib and its data to a temporary folder, damages one definition or one datum, and
requires a deliberate rejection (VerificationError with the expected message). Class tests run on the first 40 representatives.
Since v2.12 the cases run through tests/dmg.py: a source damage must be exercised (probe on the damaged lines).
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, data, ver, main
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json', 'certificates/core_t1.json']




def setcls(key, val, cls='oddodd'):
    def fn(d):
        d['classes'][cls][key] = val
    return fn


def first_rep(d):
    return d['representatives'][0]


SETUP, CLS = ['--only', 'SETUP'], ['--only', 'oddodd', '--reps', '0:40']
CT = 'certificates/core_t1.json'
CASES = [
    ('mirror without the exchange V1 <-> V2', SETUP,
     lib('c1.py', 'sw = (g[0], g[1], g[2], g[3], g[4], g[6], g[5], g[7], g[8])', 'sw = (g[0], g[1], g[2], g[3], g[4], g[5], g[6], g[7], g[8])'),
     'VerificationError'),
    ('mirror applied twice (one representative per pair of pairs)', SETUP,
     data(CT, lambda d: d.update(representatives=d['representatives'][::2])), 'representatives'),
    ('certificate digest of other U parts', SETUP, data(CT, lambda d: d.update(u_digest='0' * 64)), 'representatives'),
    ('a parity class missing from the certificate', SETUP, data(CT, lambda d: d['classes'].pop('evenodd')), 'all four parity classes'),
    ('another cascade recorded', SETUP, data(CT, lambda d: d.update(cascade=['Bj'])), 'cascade'),
    ('similarities not exchanged by the mirror', SETUP,
     lib('c1t.py', "self.sims = [(-sg * P1, -sg * p1, sg * q1), (-sg * P1, sg * q1, -sg * p1)]",
         "self.sims = [(-sg * P1, -sg * p1, sg * q1), (-sg * P1, -sg * p1, sg * q1)]"), 'exchanged'),
    ('Mix not a convex combination', SETUP,
     lib('c1t.py', "            B = lam * dom('Bj') + (1 - lam) * dom('K3')\n        else:\n            B = dom(name)\n        self.B = B\n        self.Wd = B - 1 + w\n        self.subs = (av, cv, self.Wd, mt)",
         "            B = lam * dom('Bj') + dom('K3')\n        else:\n            B = dom(name)\n        self.B = B\n        self.Wd = B - 1 + w\n        self.subs = (av, cv, self.Wd, mt)"), 'Mix'),
    ('denominator of theta_{L-1} with the wrong sign', SETUP,
     lib('c1t.py', 'self.hn, self.hd = cv + 1, self.Wd - cv + 1', 'self.hn, self.hd = cv + 1, cv + 1 - self.Wd'), 'hd >= 1'),
    ('theta_{L-1} numerator changed (n_L + 2)', SETUP,
     lib('c1t.py', 'self.hn, self.hd = cv + 1, self.Wd - cv + 1', 'self.hn, self.hd = cv + 2, self.Wd - cv + 1'), 'exactly'),
    ('mirror counted twice in the case count', CLS, data(CT, lambda d: d['classes']['oddodd']['counts'].update(Bj=d['classes']['oddodd']['counts']['Bj'] * 2)),
     'case count'),
    ('a failing case listed', CLS, data(CT, setcls('failures', ['0:0'])), 'no failure'),
    ('an invalid certificate case id', CLS, data(CT, lambda d: d['classes']['oddodd']['region'].update({'99999:0': 'BL1x'})), 'regions valid'),
    ('an unknown region listed', CLS, data(CT, lambda d: d['classes']['oddodd']['region'].update({'0:0': 'Free'})), 'regions valid'),
    ("sided bounds with X' multiplied by 100", CLS, lib('c1.py', "XP, ZP = self.XP, self.ZP", "XP, ZP = 100 * self.XP, self.ZP"), 'failing cases'),
    ('region lower bound dropped (W + 1 = 2 + w)', CLS,
     lib('c1t.py', "            B = dom(name)\n        self.B = B\n        self.Wd = B - 1 + w\n        self.subs = (av, cv, self.Wd, mt)",
         "            B = 0 * dom(name) + 2\n        self.B = B\n        self.Wd = B - 1 + w\n        self.subs = (av, cv, self.Wd, mt)"), 'failing cases'),
    ('wrong cache reuse (compositions keyed by the G piece only)', CLS, lib('c1t.py', 'k2 = str(Qpre)', 'k2 = str(g)'), 'failing cases'),
    ('the U part negated (f -> -f)', CLS,
     lib('c1.py', "        f, u1, u2 = (self.parts(x, sim) for x in U)", "        f, u1, u2 = (self.parts(x, sim) for x in U)\n        f = self.lin((-1, f))"),
     'failing cases'),
]


if __name__ == '__main__':
    sys.exit(main('verify_core_t1.py', CASES, DATA, sys.argv[1:]))
