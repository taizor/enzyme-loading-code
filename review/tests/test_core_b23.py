"""Negative tests of verify_core_b23.py (P146b_c2 / Proposition S124 (b) (C2), (C3), v2.12).

    python3 review/tests/test_core_b23.py [description substrings]

Each case copies the verifier, review/lib and its data to a temporary folder, damages one definition, and requires a
deliberate rejection (VerificationError with the expected message); a source damage must be exercised (tests/dmg.py).
Region tests run on the first 96 rows of one family.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, main

DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json']
SETUP = ['--only', 'SETUP']
TOP, J1 = ['--only', 'top', '--rows', '0:96'], ['--only', 'j1', '--rows', '0:96']
CASES = [
    ('mirror without the exchange V1 <-> V2 (symmetry applied improperly)', SETUP,
     lib('core_d.py', 'sw = (g[0], g[1], g[2], g[3], g[4], g[6], g[5], g[7], g[8])', 'sw = (g[0], g[1], g[2], g[3], g[4], g[5], g[6], g[7], g[8])'),
     'mirror images'),
    ('word of the wrong length (a two-tier similarity in place of the one-tier one)', SETUP,
     lib('short.py', 'return [(-(nw + 1), -nw, 0 * nw), (-(nw + 1), 0 * nw, -nw)]',
         'return [((nw + 1) * (nw + 1), nw * (nw + 1), -nw), ((nw + 1) * (nw + 1), -nw, nw * (nw + 1))]'), 'one-tier similarities'),
    ('theta_{j+1} changed (numerator with 2 n_{L-1})', SETUP,
     lib('short.py', "D.update(hn=(cv + 1) + word * (Wd - cv + 1),", "D.update(hn=(cv + 1) + 2 * word * (Wd - cv + 1),"), 'theta_{j+1}'),
    ('rho_bar changed (W - n_{L-1} + 2)', SETUP, lib('short.py', "hd=(Wd - cv + 1) * (Wd - word + 1), rho=Wd - word + 1,",
                                                    "hd=(Wd - cv + 1) * (Wd - word + 1), rho=Wd - word + 2,"), 'rho_bar'),
    ('denominator of theta_{L-1} with the wrong sign (top family)', SETUP,
     lib('short.py', "D.update(hn=cv + 1, hd=Wd - cv + 1, rho=None,", "D.update(hn=cv + 1, hd=cv + 1 - Wd, rho=None,"), 'theta_{L-1} exact'),
    ('a g = 0 letter in the tier-(j + 1) family', SETUP,
     lib('short.py', "Gs = generators_j12(Cl, S, core_t.twelve(S))", "Gs = generators_j12(Cl, S, core_t.twelve(S) + ['X:00/01'])"), 'twelve letters'),
    ('exit of C1 without the W term (tier-(j + 1) family)', SETUP,
     lib('short.py', "e[3:6] = [r0 * (-z1 - bb), r0 * (-z2 + aa + W), -r0 * gg]", "e[3:6] = [r0 * (-z1 - bb), r0 * (-z2 + aa), -r0 * gg]"),
     'Lemma S99 (d)'),
    ('box corners incomplete (zeta_1 = +theta only, tier-(j + 1) family)', SETUP,
     lib('short.py', "                for s1, s2 in itertools.product((1, -1), repeat=2):\n                    z1, z2 = s1 * T1, s2 * T1; e = [sp.Integer(0)] * 9; r0 = R1 * cv[8]",
         "                for s1, s2 in itertools.product((1,), (1, -1)):\n                    z1, z2 = s1 * T1, s2 * T1; e = [sp.Integer(0)] * 9; r0 = R1 * cv[8]"), 'row counts'),
    ('region lower bound dropped (W + 1 = 2 + w), top family', TOP,
     lib('short.py', "Wd = {'gen': 4 * (cv + 1) * P * av,", "Wd = {'gen': 0 * (cv + 1) * P * av + 2,"), 'failing cases'),
    ('lead coefficient without the factor W, tier-(j + 1) family', J1,
     lib('short.py', "coef = (Wd * QQ, 2 * QQ, 3 * (Wd + 1))", "coef = (QQ, 2 * QQ, 3 * (Wd + 1))"), 'failing cases'),
    # v2.12 note: testing at R1 = 0 instead of R1 = rho_bar is a stronger statement, not a damage; it still holds on all
    # 12,096 rows (class A, BENCHMARKS_v2.12.md), so it is not used as a negative test
    ('wrong cache reuse (compositions keyed by the number of terms)', J1,
     lib('short.py', "            kk = tuple(sorted(d.items()))\n            if kk not in self.cache:\n                self.cache[kk] = self.C4.from_dict(d).compose(*self.D['subs'], ctx=self.C2)",
         "            kk = len(d)\n            if kk not in self.cache:\n                self.cache[kk] = self.C4.from_dict(d).compose(*self.D['subs'], ctx=self.C2)"), 'failing cases'),
]


if __name__ == '__main__':
    sys.exit(main('verify_core_b23.py', CASES, DATA, sys.argv[1:]))
