"""Negative tests of the (C1) verifiers of Proposition S124 (v2.12): verify_core_a1.py (P146a), verify_core_bt1.py
(P146b_top), verify_core_bj1.py (P146b_j1), all through lib/c1run.verify.

    python3 review/tests/test_core_s1.py [description substrings]

Each case copies the verifier, review/lib and its data to a temporary folder, damages one definition or one datum, and
requires a deliberate rejection (VerificationError with the expected message); a source damage must be exercised
(tests/dmg.py). Class tests run on the first 30 representatives.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, data, run

DB = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json']
SETUP = ['--only', 'SETUP']
cls = lambda c: ['--only', c, '--reps', '0:30']


def first_listed(region):
    def fn(d):
        c = d['classes'][region]
        k = sorted(c['region'])[0]
        del c['region'][k]
    return fn


def drop_class(c):
    return lambda d: d['classes'].pop(c)


A1, BT, BJ = 'verify_core_a1.py', 'verify_core_bt1.py', 'verify_core_bj1.py'
CA, CT, CJ = 'certificates/core_a1.json', 'certificates/core_bt1.json', 'certificates/core_bj1.json'
CASES = [
    (A1, ('P146a: a parity class missing from the certificate', SETUP, data(CA, drop_class('evenodd')), 'exactly the parity classes')),
    (A1, ('P146a: lower word of three tiers in place of two', SETUP, lib('c1run.py', 'return c1t.RegionTop(nm, jo, to, lower=2)', 'return c1t.RegionTop(nm, jo, to, lower=3)'),
          'two tiers')),
    (A1, ('P146a: mirror applied twice (representatives halved)', SETUP, data(CA, lambda d: d.update(representatives=d['representatives'][::2])), 'representatives')),
    (A1, ('P146a: certificate of another row', SETUP, data(CA, lambda d: d.update(row='P145')), 'certificate: row')),
    (A1, ('P146a: classes of the wrong parity rule', SETUP, lib('c1run.py', "classes=[('odd', 'even'), ('even', 'odd')], cascade=['Bj', 'BL1x'],",
                                                              "classes=[('odd', 'odd'), ('even', 'even')], cascade=['Bj', 'BL1x'],"), 'parity classes')),
    (A1, ('P146a: region lower bound dropped', cls('oddeven'), lib('c1t.py', "            B = dom(name)\n        self.B = B", "            B = 0 * dom(name) + 2\n        self.B = B"), 'failing cases')),
    (BT, ('P146b_top: word of two tiers in place of one (similarities)', SETUP,
          lib('short.py', 'return [(-(nw + 1), -nw, 0 * nw), (-(nw + 1), 0 * nw, -nw)]',
              'return [((nw + 1) * (nw + 1), nw * (nw + 1), -nw), ((nw + 1) * (nw + 1), -nw, nw * (nw + 1))]'), 'one-tier similarities')),
    (BT, ('P146b_top: theta_{L-1} numerator changed', SETUP, lib('short.py', "            self.hn, self.hd, self.rho = cv + 1, self.Wd - cv + 1, None",
                                                             "            self.hn, self.hd, self.rho = cv + 2, self.Wd - cv + 1, None"), 'theta_{L-1}')),
    (BT, ('P146b_top: denominator with the wrong sign', SETUP, lib('short.py', "            self.hn, self.hd, self.rho = cv + 1, self.Wd - cv + 1, None",
                                                               "            self.hn, self.hd, self.rho = cv + 1, cv + 1 - self.Wd, None"), 'theta_{L-1}')),
    (BT, ('P146b_top: an invalid certificate case id', cls('oddodd'), data(CT, lambda d: d['classes']['oddodd']['region'].update({'99999:0': 'BL1x'})),
          'regions valid')),
    (BT, ('P146b_top: a listed case dropped (a chunk missing)', cls('eveneven'), data(CT, first_listed('eveneven')), 'counts = listed regions')),
    (BT, ('P146b_top: a parity class missing', SETUP, data(CT, drop_class('oddodd')), 'exactly the parity classes')),
    (BJ, ('P146b_j1: theta_{j+1} changed', SETUP, lib('short.py', "            self.hn = (cv + 1) + word * (self.Wd - cv + 1)",
                                                      "            self.hn = (cv + 1) + 2 * word * (self.Wd - cv + 1)"), 'theta_{j+1}')),
    (BJ, ('P146b_j1: rho_bar changed', SETUP, lib('short.py', "            self.rho = self.Wd - word + 1", "            self.rho = self.Wd - word + 2"), 'rho_bar')),
    (BJ, ('P146b_j1: the region Bj1x replaced by Bj (wrong region formula; representatives 1260-1289 contain a Bj1x case)',
          ['--only', 'oddodd', '--reps', '1260:1290'],
          lib('short.py', "        i = {'Bj': 0, 'Bj1x': 1, 'BL1x': 2}[name]", "        i = {'Bj': 0, 'Bj1x': 0, 'BL1x': 0}[name]"), 'failing cases')),
    (BJ, ('P146b_j1: wrong cache reuse (compositions keyed by the number of terms)', cls('oddodd'),
          lib('short.py', "            k2 = (tuple(sorted(dd.items())), sim)", "            k2 = (len(dd), sim)"), 'failing cases')),
    (BJ, ('P146b_j1: the U part negated', cls('eveneven'), lib('c1.py', "        f, u1, u2 = (self.parts(x, sim) for x in U)",
                                                               "        f, u1, u2 = (self.parts(x, sim) for x in U)\n        f = self.lin((-1, f))"), 'failing cases')),
    (BJ, ('P146b_j1: mirror without the exchange V1 <-> V2', SETUP,
          lib('c1.py', 'sw = (g[0], g[1], g[2], g[3], g[4], g[6], g[5], g[7], g[8])', 'sw = (g[0], g[1], g[2], g[3], g[4], g[5], g[6], g[7], g[8])'),
          'VerificationError')),
]


if __name__ == '__main__':
    sel = [c for c in CASES if not sys.argv[1:] or any(a in c[1][0] for a in sys.argv[1:])]
    bad = 0
    for script, c in sel:
        cert = {A1: CA, BT: CT, BJ: CJ}[script]
        st, out = run(script, c, DB + [cert])
        bad += st != 'REJECTED'
        print(f'{"REJECTED (ok)" if st == "REJECTED" else st}  {c[0]}', flush=True)
        if st != 'REJECTED':
            print(out[-600:])
    print(f'\n{len(sel) - bad} of {len(sel)} damaged inputs rejected (every source damage exercised)')
    sys.exit(1 if bad else 0)
