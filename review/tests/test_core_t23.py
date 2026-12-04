"""Negative tests of verify_core_t23.py (P145_c2 / Proposition S123 (C2), (C3), v2.11).

    python3 review/tests/test_core_t23.py

Each case copies the verifier, review/lib and its data to a temporary folder, damages one definition or one datum, and
requires a deliberate rejection (VerificationError with the expected message). Region tests run on the first 96 rows.
Since v2.12 the cases run through tests/dmg.py: a source damage must be exercised (probe on the damaged lines).
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, data, ver, main
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json']




def setdom(key, val):
    def fn(d):
        d['domains']['gen'][key] = val
    return fn


SETUP, GEN = ['--only', 'SETUP'], ['--only', 'gen', '--rows', '0:96']
CASES = [
    ('mirror without the exchange V1 <-> V2 (improper symmetric reduction)', SETUP,
     lib('core_d.py', 'sw = (g[0], g[1], g[2], g[3], g[4], g[6], g[5], g[7], g[8])', 'sw = (g[0], g[1], g[2], g[3], g[4], g[5], g[6], g[7], g[8])'),
     'mirror images'),
    ('a g = 0 letter included (thirteen letters)', SETUP,
     lib('core_t.py', "out = sorted(x for x, v in sing.items() if x[:2] != 'C0' and sp.expand(v[0]) != 0)",
         "out = sorted(x for x, v in sing.items() if x[:2] != 'C0' and x != 'X:00/01')"), 'twelve letters'),
    ('exit vector of C1 without the W term', SETUP,
     lib('core_t.py', "e[3:6] = [r0 * (-z1 - bb), r0 * (-z2 + aa + W), -r0 * gg]", "e[3:6] = [r0 * (-z1 - bb), r0 * (-z2 + aa), -r0 * gg]"),
     'Lemma S99 (d)'),
    ('letter block with n instead of m (the letter sits on tier L - 1)', SETUP,
     lib('core_t.py', "gg, aa, bb = (sp.sympify(x).subs(n, m) for x in sing[nm][:3])", "gg, aa, bb = (sp.sympify(x).subs(n, a) for x in sing[nm][:3])"),
     'Lemma S99 (d)'),
    ('box corners incomplete (zeta_1 = +theta only)', SETUP,
     lib('core_t.py', "                for s1, s2 in itertools.product((1, -1), repeat=2):\n                    z1, z2 = s1 * T1",
         "                for s1, s2 in itertools.product((1,), (1, -1)):\n                    z1, z2 = s1 * T1"), 'counts'),
    ('one similarity order dropped (not closed under V1 <-> V2)', SETUP,
     lib('core_d.py', 'sims += [(sg * P2, sg * p_, -sg * q_), (sg * P2, -sg * q_, sg * p_)]', 'sims += [(sg * P2, sg * p_, -sg * q_), (sg * P2, sg * p_, -sg * q_)]'),
     'closed under'),
    ('region: the similarity segment reversed (phi < plo)', SETUP,
     lib('core_d.py', 'phi = P2 - 1 - n3 * (1 + M_)', 'phi = n2 * (n3 + 1) * (1 + M_) - 1'), 'region fact'),
    ('denominator of theta_{L-1} with the wrong sign', SETUP,
     lib('core_t.py', 'hn=cv + 1, hd=Wd - cv + 1, exact=True,\n                lowfacts=dict(hd_minus_1=Wd - cv,',
         'hn=cv + 1, hd=cv + 1 - Wd, exact=True,\n                lowfacts=dict(hd_minus_1=cv - Wd,'), 'region fact'),
    ('region changed: the lower bound of W dropped (W + 1 = 2 + w)', GEN,
     lib('core_d.py', "Wd = {'gen': 4 * (cv + 1) * P * av,", "Wd = {'gen': 0 * (cv + 1) * P * av + 2,"), 'failing cases'),
    ('lead and c roles exchanged in the tester of the top family (lib/c23t.py; v2.11 put this damage in lib/c23.py, which the top tester does not run)', GEN,
     lib('c23t.py', 'parts = [self.split(r[1]), self.split(r[0]), self.split(r[2])]', 'parts = [self.split(r[0]), self.split(r[1]), self.split(r[2])]'),
     'failing cases'),
    ('lead coefficient without the factor W (Wd QQ -> QQ)', GEN,
     lib('core_d.py', 'coef = (Wd * QQ, 2 * QQ, 3 * (Wd + 1))', 'coef = (QQ, 2 * QQ, 3 * (Wd + 1))'), 'failing cases'),
    ('lead coefficient negated', GEN, lib('core_d.py', 'coef = (Wd * QQ, 2 * QQ, 3 * (Wd + 1))', 'coef = (-Wd * QQ, 2 * QQ, 3 * (Wd + 1))'),
     'failing cases'),
    ('exact test with the theta-free part negated (hn B - hd A)', GEN,
     lib('c23t.py', 'Ls.append(cf * (hd * T.get(0, Z) + hn * T.get(1, Z)))', 'Ls.append(cf * (hn * T.get(1, Z) - hd * T.get(0, Z)))'),
     'failing cases'),
]


if __name__ == '__main__':
    sys.exit(main('verify_core_t23.py', CASES, DATA, sys.argv[1:]))
