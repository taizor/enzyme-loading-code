"""Negative tests of verify_vertex.py (v2.28): each damage makes a false claim or removes a needed hypothesis and must be
rejected.

    python3 review/tests/test_vertex.py
"""
import gzip, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import ver, lib, main
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json', 'certificates/s88_cert.json.gz', 'certificates/vertex_cert.json.gz']
V = 'verify_vertex.py'


def gzdata(fname, fn):
    def f(T):
        p = os.path.join(T, fname); d = json.load(gzip.open(p, 'rt')); fn(d); json.dump(d, gzip.open(p, 'wt'))
        return None
    return f


def drop_part(d):
    d.pop(sorted(d)[0])


def bad_index(d):
    k = sorted(d)[2]
    cl = d[k]['certs']['base']
    for x in cl:
        if isinstance(x[2], list) and x[2] and x[2][0] != 'split':
            x[2][0][0] = 10 ** 6
            return
    raise AssertionError('no multiplier certificate to damage')


def drop_cert(d):
    k = sorted(d)[3]
    d[k]['certs']['base'] = d[k]['certs']['base'][:-1]


# v2.28 log: 'no extra last form at even T' was not rejected: the shorter generator list made the certificate check raise
# IndexError (verifier defect, fixed in lib/vertex.check_cert: malformed or out-of-range certificates are rejected).
CASES = [
    ('no extra last form at even T', [], lib('vertex.py', "            G1 = G1 + [z * z - bx * z - (bx - dx), z - bx, D.w2 * (z - bx), z * (z - bx)]\n", "            G1 = G1\n"), 'CERT'),
    # v2.28 log: 'Lc = 3 M + m (too large)' was not rejected: every one of the 2,976 certificates uses the sided bound
    # (alternative 0); the flip comparison of the stop on L - 2 is never needed, so the damage changes nothing that is
    # checked (inappropriate test). Removed.
    ('smaller side treated as larger', [], lib('vertex.py', "    return X * M + Z * m if larger else (X - 1) * M + (Z + 1) * m", "    return X * M + Z * m if larger else (X - 2) * M + (Z + 2) * m"), 'CHAIN'),
    ('tau = 1 slice E_even >= 6', [], ver(V, "check(nn_(Eseg(0, 2, 4) - 5, m)", "check(nn_(Eseg(0, 2, 4) - 6, m)"), 'SLICES'),
    ('extra form beta + 1', [], lib('vertex.py', "    dx = (fb + 1) * (n0v * nu * Lam * (fa + 1) + D.E2 * (fa + 1) + fa)", "    dx = (fb + 1) * (n0v * nu * Lam * (fa + 1) + D.E2 * (fa + 1) + fa) + 1"), 'SLICES'),
    ('chain carrier with ratio -n', [], ver(V, "check(set(CHAIN) == {(-n - 1, -n, 0), (-n - 1, 0, -n)}", "check(set(CHAIN) == {(-n, -n, 0), (-n - 1, 0, -n)}"), 'TABLE'),
    ('one part missing from the certificates', [], gzdata('certificates/vertex_cert.json.gz', drop_part), 'CERT'),
    ('one inequality without certificate', [], gzdata('certificates/vertex_cert.json.gz', drop_cert), 'CERT'),
    # v2.29: effective replacements of the two removed damages; the second is the permanent regression test of the
    # out-of-range certificate index (verifier defect of v2.28).
    ('T >= 4 constant S0 >= 11 (false: S0 = 10 at T = 4, all sizes 1)', [], lib('vertex.py', "T4 = (10, 5, 16)", "T4 = (11, 5, 16)"), 'SLICES'),
    ('certificate with an out-of-range generator index', [], gzdata('certificates/vertex_cert.json.gz', bad_index), 'CERT'),
    ('a first-letter point dropped from H_0', [], lib('vertex.py', "        if v[0] == 1:\n            H0.append((0, v[1], v[2]))", "        if v[0] == 1 and len(H0) < 8:\n            H0.append((0, v[1], v[2]))"), 'TABLE'),
    ('pruning keeps only one letter per ratio sign', [], lib('vertex.py', "            if ge(s1 * a2, s1 * a_) and ge(s2 * b2, s2 * b_) and (j < k or", "            if (j < k or"), 'CHAIN'),
    # v2.28 log: 'T >= 4 bound S0 >= 11' was not rejected: no certificate uses the constraint S0 >= 10, so a false
    # stronger version changes nothing that is checked (inappropriate test; the bound itself is U-T4 of verify_s88.py). Removed.
]
if __name__ == '__main__':
    sys.exit(main(V, CASES, DATA, sys.argv[1:]))
