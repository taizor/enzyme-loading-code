#!/usr/bin/env python3
"""Phase 16 (Lemma S57, the open end): certificates that every middle letter's column into the final state is a
nonnegative combination of last letters' columns into the final state.

For each middle letter g with a nonzero final column: a support J of last letters, a denominator D and numerators P_j
(polynomials in n, W with integer coefficients) such that D * col_g = sum_j P_j * col_j entrywise, D > 0 and P_j >= 0 on
n >= 1, W >= 2n - 1 (after n = 1 + a, W = 2a + 1 + s: all coefficients of P_j >= 0, those of D >= 0 with a positive
constant term).  Support from an LP at sample points, coefficients by exact linear solve (as ksp_prefix_end.py).
Every statement about the certificates is checked in Lean (EL.S57); this script only searches.

usage: python3 -I converter/s57_prefix_end.py DBJSON OUT.json
"""
import json, sys, hashlib
import numpy as np, sympy as sp
from scipy.optimize import linprog

dbpath, out = sys.argv[1], sys.argv[2]
raw = open(dbpath, 'rb').read(); db = json.loads(raw)
L1 = ['001001', '001100', '001010', '100001', '100100', '100010', '010001', '010100', '010010']
RP = ['101', '011', '110']
STATES = ['000000'] + L1 + [lp + r for lp in RP for r in RP] + ['111111']
IDX = {s: i for i, s in enumerate(STATES)}
n, W, a, s = sp.symbols('n W a s')

def poly(terms): return sp.expand(sum(c * W**dW * n**dn for dW, dn, c in terms))
def col(r): return {IDX[x]: poly(t) for x, y, t in r['entries'] if IDX[y] == 19 and poly(t) != 0}
MID = [col(r) for r in db['types']['mid']]
LAST = [col(r) for r in db['types']['last']]
def num(c, nv, Wv):
    v = np.zeros(20)
    for j, e in c.items(): v[j] = float(e.subs({n: nv, W: Wv}))
    return v
def sub(p): return sp.Poly(sp.expand(p.subs(W, 2 * a + 1 + s).subs(n, 1 + a)), a, s)
def nonneg(p): return all(c >= 0 for c in sub(p).coeffs())
def pos(p):
    q = sub(p); return all(c >= 0 for c in q.coeffs()) and q.coeff_monomial(1) > 0
def enc_poly(p):
    P = sp.Poly(sp.expand(p), W, n); out = []
    for (dW, dn), c in P.terms():
        c = int(c); out.append(dn + 256 * dW + 256 ** 7 * (2 * abs(c) + (1 if c < 0 else 0)))
    return out
samples = [(2, 7.0), (1, 3.0), (3, 40.0), (5, 9.0), (1, 1.0), (4, 7.0)]
CN = {sm: np.array([num(c, *sm) for c in LAST]) for sm in samples}
certs, openl, empty = [], [], []
for g, o in enumerate(MID):
    if not o: empty.append(g); continue
    got = None
    for sm in samples:
        res = linprog(np.zeros(len(LAST)), A_eq=CN[sm].T, b_eq=num(o, *sm), bounds=(0, None), method='highs-ds')
        if res.status != 0: continue
        sup = [int(j) for j in np.where(res.x > 1e-10)[0]]
        rows = sorted(set().union(*[LAST[j].keys() for j in sup]) | set(o.keys()))
        M = sp.Matrix([[LAST[j].get(r, 0) for j in sup] for r in rows]); rhs = sp.Matrix([o.get(r, 0) for r in rows])
        cs = sp.symbols(f'c0:{len(sup)}')
        sol = sp.linsolve((M, rhs), *cs)
        if not sol: continue
        sol = list(sol)[0]
        if any(x.free_symbols - {n, W} for x in sol): continue
        fr = [sp.fraction(sp.cancel(sp.together(x))) for x in sol]
        D = sp.lcm([d for _, d in fr]) if fr else sp.Integer(1)
        Ps = [sp.expand(sp.cancel(x * D)) for x in sol]
        if not pos(D):
            D, Ps = -D, [-p for p in Ps]
        if pos(D) and all(nonneg(p) for p in Ps):
            keep = [(j, p) for j, p in zip(sup, Ps) if p != 0]
            got = {'mid': g, 'den': enc_poly(D), 'sup': [j for j, _ in keep], 'num': [enc_poly(p) for _, p in keep]}
            break
    if got: certs.append(got)
    else: openl.append(g)
    if g % 50 == 0: print(g, len(certs), len(openl), flush=True)
json.dump({'db_sha256': hashlib.sha256(raw).hexdigest(), 'empty': empty, 'open': openl, 'certs': certs},
          open(out, 'w'))
print('mid', len(MID), 'empty', empty, 'certs', len(certs), 'open', openl)
