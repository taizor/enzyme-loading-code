"""Probe of the class rising at L - 1 (Theorem S88): tails = rise generator on tier L - 1 (n = b) x last generator (n = c),
cut L - 2; (C1) with h_{L-2} by the 8 pieces (X, Z, Pi at tier L - 2 from the region of lib/uparts with a = n_{L-2}),
(C2') E - |s_c| >= 0 for the K and mirrored P rows. usage: python3 explore/v223/s88_probe.py OUT.pkl"""
import sys, json, pickle, time
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v221')
import sympy as sp, core_d as K, uparts as U, deadparts as D
from u_cert import lp
t0 = time.time()
n, W = K.n, K.W
a, b, c = U.a, U.b, U.c
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
Rs = dict(K.rises(db, set(gc['types']['mid']['generators'])))
Cl = dict(K.last_cols(db, set(gc['types']['last']['generators'])))
tails = {}
for ci, cvv in Cl.items():
    colv = sp.Matrix([sp.expand(e.subs(n, c)) for e in cvv])
    for rr, M in Rs.items():
        t = tuple((M.subs(n, b) * colv).applyfunc(sp.expand))
        if any(e != 0 for e in t):
            tails.setdefault(t, []).append((rr, ci))
print('tails', len(tails), 'products', sum(len(v) for v in tails.values()), round(time.time() - t0), flush=True)

def lvl2(f, fa, todd):
    X = (fa + 1) * f['Xp'] + (0 if todd else fa)
    Z = (fa + 1) * f['Zp'] + (fa if todd else 0)
    return X, Z, (fa + 1) * f['Pp']

def c1(u, fa, fb, fc):
    for todd in (0, 1):
        f = U.forms(fa, fb, fc, todd)
        sf, s1, s2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in u)
        X, Z, P = lvl2(f, fa, todd)
        for nm, bnd, pc in U.pieces(-s1, -s2, X, Z, P, 1 - todd):
            F = sf - bnd
            if not U.nonneg(F) and lp(F, U.generators(f['G'], pc)) is None:
                return False
    return True

def c2(row, fa, fb, fc):
    for todd in (0, 1):
        f = U.forms(fa, fb, fc, todd)
        sc, k1, k2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in row)
        if not U.nonneg(k1):
            return False
        P = (fa + 1) * f['Pp']
        E = D.alive_E(k1, U.absp(k2), f['fW'], P)
        for F in (E, E - U.absp(sc)):
            if not U.nonneg(F) and lp(F, U.generators(f['G'], [])) is None:
                return False
    return True

Up = {}; KP = {}
for t in tails:
    if any(e != 0 for e in t[0:3]): Up.setdefault(t[0:3], []).append(t)
    for row in (t[3:6], (t[6], t[8], t[7])):
        if any(e != 0 for e in row): KP.setdefault(row, []).append(t)
print('U parts', len(Up), 'K/P rows', len(KP), flush=True)
base = (1 + U.A, 1 + U.B, 1 + U.C)
badU = [u for u in Up if not c1(u, *base)]
print('C1 fails (base domain)', len(badU), round(time.time() - t0), flush=True)
badK = [r for r in KP if not c2(r, *base)]
print('C2 fails (base domain)', len(badK), round(time.time() - t0), flush=True)
pickle.dump({'tails': tails, 'badU': badU, 'badK': badK}, open(sys.argv[1], 'wb'))
