#!/usr/bin/env python3
"""Phase 11 (C): search for multiplier certificates of the 16 piece cases of U classes on the strengthened 5-variable
region (EnzymeLoadingLean/ULowM.lean), with exact rational reconstruction and an exact residual check.
Inputs only from the repository's Lean data (converter/leandata.py).  The floating LP only proposes candidates; a case is
kept only if D*p - sum A_k * prod g has nonnegative exact coefficients (and the Lean kernel checks it again).
Usage: python3 -I converter/ulowm_search.py <repo> <out.json> [--ext] [u ...|remaining-base]"""
import sys, os, json, time, itertools
from fractions import Fraction
from math import lcm
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leandata, sympy as sp, numpy as np
from scipy.optimize import linprog

b, c, W = sp.symbols('b c W'); B, C, E, F, V = sp.symbols('B C E F V'); VS = (B, C, E, F, V)
Xq = 1 + E; R = 1 + E + F; bb = 1 + B; cc = 1 + C; P = Xq + R + 2; X = P + Xq; Z = R + 1
Wsub = 2 * bb * P + bb * cc * X - 1 + V
CASES = [(False, True, True, True), (False, True, True, False), (False, True, False, True), (False, True, False, False),
         (False, False, True, True), (False, False, True, False), (False, False, False, True), (False, False, False, False),
         (True, True, True, True), (True, True, True, False), (True, True, False, True), (True, True, False, False),
         (True, False, True, True), (True, False, True, False), (True, False, False, True), (True, False, False, False)]

def S(e): return sp.expand(sp.sympify(e).subs({b: bb, c: cc, W: Wsub}, simultaneous=True))
def pieceBnd(d1, d2, par, s1, s2, big):
    m1 = d1 if s1 else -d1; m2 = d2 if s2 else -d2
    M = m2 if big else m1; m = m1 if big else m2
    if s1 != s2:
        sel = (not (s2 if big else s1)) if par else (s2 if big else s1)
        return (X * M + Z * m) if sel else ((X - 1) * M + (Z + 1) * m), [m1, m2, M - m]
    return (M - m) * (X if ((not s1) if par else s1) else X - 1) + m * (P - 1), [m1, m2, M - m]
EXT = '--ext' in sys.argv  # ULowM2: extras ++ [b0 form, bL2 form] (EnzymeLoadingLean/ULowDom2.lean)
if EXT: sys.argv.remove('--ext')
def extras(par):
    if par: ex = [Wsub + 1 - (cc * (bb + 1) * X + Z + cc)]
    else: ex = [Wsub + 1 - ((cc + 1) * (bb + 1) * Z + cc * (2 * ((bb + 1) * (X - P) + bb) + 1)),
                Wsub + 1 - (2 * bb * P + bb * cc * X + bb * cc)]
    if EXT:
        b0 = (2 * (bb + 1) * (cc + 1) * Z + (bb + 1) * (2 * X - P) + 2 * bb * (cc + 1)) if par else \
             ((bb + 1) * (cc + 1) * (2 * X - P) + 2 * (bb + 1) * Z + 2 * bb * (cc + 1))
        ex += [2 * (Wsub + 1) - b0, 2 * (Wsub + 1) - ((bb + 1) * (cc + 2) * P + 2 * bb * (cc + 1))]
    return ex
def D_(e): return {k: Fraction(int(v)) for k, v in sp.Poly(sp.expand(e), *VS).as_dict().items()}
def mul(p, q):
    r = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = tuple(x + y for x, y in zip(k1, k2)); r[k] = r.get(k, 0) + v1 * v2
    return {k: v for k, v in r.items() if v != 0}
def cases(R_, u):
    sf, s1, s2 = (S(leandata.kpoly_sympy(p, b, c, W)) for p in R_.upart(u))
    out = []
    for key in CASES:
        par, g1, g2, big = key
        bd, cons = pieceBnd(-s1, -s2, par, g1, g2, big)
        out.append((key, D_(sf - bd), [D_(x) for x in cons + extras(par)]))
    return out
def mons(deg): return [e for e in itertools.product(range(deg + 1), repeat=5) if sum(e) <= deg]
def gens(gs, prods):
    G = [((i,), g) for i, g in enumerate(gs)]
    if prods: G += [((i, j), mul(gs[i], gs[j])) for i in range(len(gs)) for j in range(i, len(gs))]
    return G
def exact_check(p, G, lam):
    r = dict(p)
    for (ix, g), l in zip(G, lam):
        if l:
            for k, v in mul(l, g).items(): r[k] = r.get(k, 0) - v
    return all(v >= 0 for v in r.values())
def try_lp(p, gs, deg, prods):
    G = gens(gs, prods); ms = mons(deg); cols = []; keys = set(p)
    for gi, (ix, g) in enumerate(G):
        for a in ms:
            col = {tuple(x + y for x, y in zip(k, a)): v for k, v in g.items()}; keys |= set(col); cols.append((gi, a, col))
    keys = sorted(keys); idx = {k: i for i, k in enumerate(keys)}
    A = np.zeros((len(keys), len(cols))); bv = np.array([float(p.get(k, 0)) for k in keys])
    for i, (_, _, col) in enumerate(cols):
        for k, v in col.items(): A[idx[k], i] = float(v)
    r = linprog(np.ones(len(cols)), A_ub=A, b_ub=bv, bounds=(0, None), method='highs')
    if r.status != 0: return None
    for den in (1, 2, 4, 6, 12, 60, 120, 1000, 10 ** 4, 10 ** 6):
        lam = [dict() for _ in G]
        for (gi, a, _), x in zip(cols, r.x):
            if x > 1e-11:
                q = Fraction(x).limit_denominator(den)
                if q > 0: lam[gi][a] = lam[gi].get(a, 0) + q
        if exact_check(p, G, lam): return G, lam, den
    return 'recon-fail'
def certify(p, gs):
    if all(v >= 0 for v in p.values()): return dict(method='direct', D=1, cert=[])
    fail = None
    for prods, deg in ((False, 0), (False, 1), (False, 2), (True, 0), (True, 1), (False, 3), (True, 2)):
        res = try_lp(p, gs, deg, prods)
        if res is None: continue
        if res == 'recon-fail': fail = 'recon-fail'; continue
        G, lam, den = res
        Dd = 1
        for l in lam:
            for v in l.values(): Dd = lcm(Dd, v.denominator)
        cert = []
        for (ix, g), l in zip(G, lam):
            if l:
                terms = sorted(([int(v * Dd), list(k)] for k, v in l.items()), key=lambda t: strip(t[1]))
                cert.append([list(ix), [[co, strip(k)] for co, k in terms]])
        return dict(method=('prod' if prods else 'mult') + str(deg), D=Dd, cert=cert)
    return dict(method=fail or 'lp-infeasible', D=0, cert=None)
def strip(k):
    k = list(k)
    while k and k[-1] == 0: k.pop()
    return k
if __name__ == '__main__':
    repo, out = sys.argv[1], sys.argv[2]
    R_ = leandata.Repo(repo)
    todo = [u for u in R_.remaining() if R_.modes[u] == 0] if sys.argv[3] == 'remaining-base' else [int(x) for x in sys.argv[3:]]
    res = json.load(open(out)) if os.path.exists(out) else {}
    for u in todo:
        if str(u) in res: continue
        t0 = time.time(); cs = []
        for key, p, gs in cases(R_, u): cs.append(certify(p, gs))
        res[str(u)] = dict(cases=cs, ok=all(x['cert'] is not None for x in cs), sec=round(time.time() - t0, 2))
        print(u, res[str(u)]['ok'], res[str(u)]['sec'], [x['method'] for x in cs if x['method'] != 'direct'], flush=True)
        json.dump(res, open(out, 'w'))
