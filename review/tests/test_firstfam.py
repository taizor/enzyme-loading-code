"""Negative tests of verify_firstfam.py (v2.28).

    python3 review/tests/test_firstfam.py
"""
import gzip, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import ver, lib, main
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json', 'certificates/s88_cert.json.gz', 'certificates/firstfam_cert.json.gz']
V = 'verify_firstfam.py'


def gzdata(fname, fn):
    def f(T):
        p = os.path.join(T, fname); d = json.load(gzip.open(p, 'rt')); fn(d); json.dump(d, gzip.open(p, 'wt'))
        return None
    return f


def drop_tail(d):
    d.pop(sorted(d)[0])


def drop_dead(d):
    k = sorted(d)[5]
    d[k]['certs']['base']['dead'] = d[k]['certs']['base']['dead'][:-1]


# v2.28 log: 'dead stop letters without the X letters of ratio n' was first expected at CERT; the verifier rejects it
# earlier, at DOM (the domination of the ratio n - 1 carriers needs those letters): the expected message was wrong.
# 'no Q_0, Q_{L-2} constraints' was not rejected: the shorter generator list made the certificate check raise IndexError
# (verifier defect, fixed in lib/vertex.check_cert).
CASES = [
    ('no Q_0, Q_{L-2} constraints', [], lib('vertex.py', "        if qx:\n            G = G + qforms(f, fa, fb, 1 + U.N0, 1 + U.S0 + U.S1)\n", "        if qx:\n            G = G\n"), 'CERT'),
    ('delta_0 + 1', [], lib('vertex.py', "    d0 = (2 * n0 + 1) * Pi * (fa + 1) * (fb + 1) - 1", "    d0 = (2 * n0 + 1) * Pi * (fa + 1) * (fb + 1)"), 'CERT'),
    ('delta_0 rule claim off by one', [], ver(V, "check(rl[0][1] == (2 * ns[0] + 1) * Pi_ * (a_ + 1) * (b_ + 1) - 1 and", "check(rl[0][1] == (2 * ns[0] + 1) * Pi_ * (a_ + 1) * (b_ + 1) and"), 'QFORMS'),
    ('dead stop letters without the X letters of ratio n', [], lib('firstfam.py', "        if nm.startswith('X:') or nm.startswith('uT'):", "        if (nm.startswith('X:') or nm.startswith('uT')) and sp.expand(g - K.n) != 0:"), 'DOM'),
    ('ratio -1 carrier dominated with G >= 0 only', [], ver(V, "    G1 = xq + zq + gq ", "    G1 = gq "), 'DOM'),
    ('C1 kills K', [], ver(V, "        check(kent and pz, f'CLASS: {nm} enters K and kills P')", "        check(kz and pz, f'CLASS: {nm} enters K and kills P')"), 'CLASS'),
    ('23 open tails', [], ver(V, "check(len(openT) == 24, 'MAP: 24 with an open U part')", "check(len(openT) == 23, 'MAP: 24 with an open U part')"), 'MAP'),
    ('one tail missing from the certificates', [], gzdata('certificates/firstfam_cert.json.gz', drop_tail), 'CERT'),
    ('one dead inequality without certificate', [], gzdata('certificates/firstfam_cert.json.gz', drop_dead), 'CERT'),
    ('alive compensation reduced by |s_c| + 10^6', [], lib('firstfam.py', "            yield ((todd, pn), sf - bnd + E - U.absp(sc), G, pc)", "            yield ((todd, pn), sf - bnd + E - 2 * U.absp(sc) - 10 ** 6, G, pc)"), 'CERT'),
]
if __name__ == '__main__':
    sys.exit(main(V, CASES, DATA, sys.argv[1:]))
