"""C3D (v2.8): exact integer polynomial arithmetic in (W, n) for the cone certificates of the vertex letters.

A polynomial is a dict {(deg_W, deg_n): int}. The domain of Lemma S55 is n >= 1, W >= 2n - 1; with n = a + 1 and
W = s + 2a + 1 it is the orthant a, s >= 0 (n = 1 is a = 0, W = 2n - 1 is s = 0). A rational function num/den is
nonnegative on the domain when num and den, written in (a, s), have single-signed coefficients of the same sign, and the
denominator has a nonzero constant term (then den does not vanish on the orthant).
"""
from math import comb


def from_terms(tl):
    out = {}
    for x, y, c in tl:
        out[(x, y)] = out.get((x, y), 0) + c
    return {k: v for k, v in out.items() if v}


def add(p, q, f=1):
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, 0) + f * v
    return {k: v for k, v in out.items() if v}


def mul(p, q):
    out = {}
    for (a1, b1), c1 in p.items():
        for (a2, b2), c2 in q.items():
            k = (a1 + a2, b1 + b2)
            out[k] = out.get(k, 0) + c1 * c2
    return {k: v for k, v in out.items() if v}


def to_domain(p):
    """substitute n = a + 1, W = s + 2a + 1: {(deg_s, deg_a): int}"""
    out = {}
    for (dw, dn), c in p.items():
        # W^dw = sum_{i+j+k=dw} multinomial s^i (2a)^j 1^k ; n^dn = sum_l C(dn,l) a^l
        for i in range(dw + 1):
            for j in range(dw - i + 1):
                m = comb(dw, i) * comb(dw - i, j) * (2 ** j)
                for l in range(dn + 1):
                    k = (i, j + l)
                    out[k] = out.get(k, 0) + c * m * comb(dn, l)
    return {k: v for k, v in out.items() if v}


def sign_on_domain(p):
    """+1 or -1 if all coefficients in (s, a) have that sign, 0 otherwise (also for the zero polynomial)"""
    q = to_domain(p)
    if not q:
        return 0
    if all(v > 0 for v in q.values()):
        return 1
    if all(v < 0 for v in q.values()):
        return -1
    return 0


def const_term_on_domain(p):
    return to_domain(p).get((0, 0), 0)


def evaluate(p, nv, Wv):
    return sum(c * Wv ** x * nv ** y for (x, y), c in p.items())
