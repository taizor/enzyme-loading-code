"""Probe of Proposition S137 (closed words without a rise): 42 level-1 last generators (three variables, L1 -> final), cut L - 1.
(C1) with h_{L-1} by the 8 pieces, K/P rows by the K/P term bound (m = 2 Pi_{L-1} - 2). usage: python3 explore/v225/s137_probe.py OUT.pkl"""
import sys, json, pickle, time
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v221')
import sympy as sp, core_d as K, uparts as U, deadparts as D
from u_cert import lp
n, W = K.n, K.W; a, b, c = U.a, U.b, U.c
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
G = set(gc['types']['last']['generators'])
tails = {}
for r in db['types']['last']:
    if r['id'] in G and K.ncols(r) == 3:
        E = K.s53(r)
        t = tuple(sp.expand(sp.sympify(E.get((s, '111111'), 0)).subs(n, c)) for s in K.L1)
        if any(e != 0 for e in t): tails.setdefault(t, []).append(r['id'])
def kind(t):
    u = any(e != 0 for e in t[1:3]); kp = any(e != 0 for e in t[3:9])
    return 'mixed' if u and kp else ('U-only' if u else ('K/P-only' if kp else 'f-only'))
from collections import Counter
print(len(tails), Counter(kind(t) for t in tails))

def lvl(f, fa, fb, todd):
    X2 = (fa + 1) * f['Xp'] + (0 if todd else fa); Z2 = (fa + 1) * f['Zp'] + (fa if todd else 0)
    X3 = (fb + 1) * X2 + (fb if todd else 0); Z3 = (fb + 1) * Z2 + (0 if todd else fb)
    return X3, Z3, (fb + 1) * (fa + 1) * f['Pp'], todd

def c1(u, fa, fb, fc):
    for todd in (0, 1):
        f = U.forms(fa, fb, fc, todd)
        sf, s1, s2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in u)
        X, Z, P, par = lvl(f, fa, fb, todd)
        for nm, bnd, pc in U.pieces(-s1, -s2, X, Z, P, par):
            F = sf - bnd
            if not U.nonneg(F) and lp(F, U.generators(f['G'], pc)) is None: return False
    return True
def c2(row, fa, fb, fc):
    for todd in (0, 1):
        f = U.forms(fa, fb, fc, todd)
        sc, k1, k2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in row)
        if not U.nonneg(k1): return False
        E = D.alive_E(k1, U.absp(k2), f['fW'], lvl(f, fa, fb, todd)[2])
        for F in (E, E - U.absp(sc)):
            if not U.nonneg(F) and lp(F, U.generators(f['G'], [])) is None: return False
    return True
base = (1 + U.A, 1 + U.B, 1 + U.C)
res = {}
for t in tails:
    u = t[0:3]; rows = [r for r in (t[3:6], (t[6], t[8], t[7])) if any(e != 0 for e in r)]
    res[t] = (kind(t), c1(u, *base) if any(e != 0 for e in u[1:3]) or u[0] != 0 else None, [c2(r, *base) for r in rows])
print(Counter((k, c, tuple(x)) for k, c, x in res.values()))
pickle.dump({'tails': tails, 'res': res}, open(sys.argv[1], 'wb'))
