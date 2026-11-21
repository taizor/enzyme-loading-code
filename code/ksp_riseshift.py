"""Test of the shift inclusion: for single-variable prefixes p on tiers 0..j-1, a rise letter R at tier j and a level-2
single-variable letter M at tier j+1:   p R_j M_{j+1}  in  cone{ p' R'_{j+1} : p' a single-variable prefix on tiers 0..j }.
If true for every j, every word that rises at j is a nonnegative combination of words that rise at L-1 (Theorem 103).
Usage: ksp_riseshift.py n0,..,n_{j+1} j Wfactor nsample [seed]   (W = Wfactor; give an absolute W)"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import numpy as np, random
from scipy.optimize import linprog
import ksp_l12class as B, ksp_l1class as A
ns = [int(v) for v in _a[1].split(",")]; j = int(_a[2]); Wv = float(_a[3]); NS = int(_a[4]); random.seed(int(_a[5]) if len(_a) > 5 else 1)
FIRST = [A.lam(Lt, [A.TL.INIT], A.L1) for Lt, (vb, ch) in A.LET["first"] if len(vb) == 1]
MID = [A.lam(Lt, A.L1, A.L1) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 1]
MID12 = [A.lam(Lt, A.L1, B.L2) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 2]
MID22 = [A.lam(Lt, B.L2, B.L2) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 1]
def rays(V):
    V = V[np.abs(V).max(1) > 0]; X = V / np.abs(V).max(1)[:, None]; X = np.unique(np.round(X, 12), axis=0); alive = np.ones(len(X), bool)
    for i in range(len(X)):
        alive[i] = False; G = X[alive]
        if linprog(np.zeros(len(G)), A_eq=G.T, b_eq=X[i], bounds=(0, None), method="highs").status != 0: alive[i] = True
    return X[alive]
P = rays(np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in FIRST])); cones = [P]
for t in range(1, j + 1):
    P = rays(np.vstack([P @ A.mat(e, ns[t], Wv) for e in MID])); cones.append(P)
Pm, Pj = cones[j - 1], cones[j]
G = rays(np.vstack([Pj @ A.mat(e, ns[j + 1], Wv) for e in MID12]))
print(f"n = {ns}, j = {j}, W = {Wv}: prefix rays at cut {j-1}: {len(Pm)}, at cut {j}: {len(Pj)}; level-2 generators (rise at {j+1}): {len(G)}", flush=True)
bad = 0; worst = 0
for _ in range(NS):
    p = Pm[random.randrange(len(Pm))]; R = A.mat(random.choice(MID12), ns[j], Wv); M = A.mat(random.choice(MID22), ns[j + 1], Wv)
    v = p @ R @ M
    if np.abs(v).max() == 0: continue
    v = v / np.abs(v).max()
    res = linprog(np.zeros(len(G)), A_eq=G.T, b_eq=v, bounds=(0, None), method="highs")
    bad += res.status != 0
print(f"  sampled {NS} products p R_j M_(j+1): outside the cone: {bad}")
import collections
K12 = ["+".join(v[0] for v in vb) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 2]
K22 = [vb[0][0] for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 1]
st = collections.Counter()
for _ in range(NS):
    ip = random.randrange(len(Pm)); i1 = random.randrange(len(MID12)); i2 = random.randrange(len(MID22))
    v = Pm[ip] @ A.mat(MID12[i1], ns[j], Wv) @ A.mat(MID22[i2], ns[j + 1], Wv)
    if np.abs(v).max() == 0: continue
    v = v / np.abs(v).max()
    out = linprog(np.zeros(len(G)), A_eq=G.T, b_eq=v, bounds=(0, None), method="highs").status != 0
    st[(K12[i1], K22[i2], out)] += 1
for k in sorted(st): print("  ", k, st[k])
