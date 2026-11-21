"""Shift inclusion with the KP slack cone (candidate for an induction on the rise tier):
   p R_j M_{j+1}  in  cone{ p' R'_{j+1} }  +  K_{j+1},
 K_t = pure KP rows nonnegative on the KP parts of the level-2 right cone C_t (suffix tiers t+1..L-1 by C0, last generators).
 If true for every j, the classes that rise at j <= L-2 follow from the class that rises at L-1 (Theorem 103), since
 K_t M is in K_{t+1} for every letter M and K_{L-1} is nonnegative on the last generators.
Usage: ksp_riseshift2.py n0,..,nL j Wfactor(x W*) nsample [seed] [all]   ('all': every (ray, rise, letter) triple)"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import numpy as np, random, collections
from scipy.optimize import linprog
import ksp_l12class as B, ksp_l1class as A
ns = [int(v) for v in _a[1].split(",")]; j = int(_a[2]); L = len(ns) - 1; Ws = A.wstar(ns); Wv = float(_a[3]) * Ws; NS = int(_a[4]); random.seed(int(_a[5]) if len(_a) > 5 else 1)
FIRST = [A.lam(Lt, [A.TL.INIT], A.L1) for Lt, (vb, ch) in A.LET["first"] if len(vb) == 1]
MID = [A.lam(Lt, A.L1, A.L1) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 1]
MID12 = [A.lam(Lt, A.L1, B.L2) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 2]
MID22 = [A.lam(Lt, B.L2, B.L2) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 1]
K12 = ["+".join(v[0] for v in vb) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 2]
K22 = [vb[0][0] for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 1]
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
# KP parts of the right cone at cut j+1
cols = np.zeros((len(B.GEN2F), 9))
for k, ents in enumerate(B.GEN2F):
    for jj, f in ents: cols[k, jj] = f(ns[L], Wv)
C = cols[:, 6:9]; C = C[np.abs(C).max(1) > 0]
for t in range(L - 1, j + 1, -1):
    C = np.vstack([(A.mat(e, ns[t], Wv)[6:9, 6:9] @ C.T).T for e in MID22]); C = C[np.abs(C).max(1) > 0]
    C = np.unique(np.round(C / np.abs(C).max(1)[:, None], 13), axis=0)
C = C / np.abs(C).max(1)[:, None]
print(f"n = {ns}, j = {j}, W = {Wv:.2f} ({_a[3]} W*): prefix rays {len(Pm)} / {len(Pj)}; generators {len(G)}; KP parts of C_{j+1}: {len(C)} (min kp/|.| = {C[:, 2].min():.3f})", flush=True)
def inside(v, slack=True):
    v = v / np.abs(v).max(); m = len(G)
    if not slack: return linprog(np.zeros(m), A_eq=G.T, b_eq=v, bounds=(0, None), method="highs").status == 0
    # (v - G^T lam)[0:6] = 0;  C (v - G^T lam)[6:9] >= 0  <=>  (C G[:,6:9]^T) lam <= C v[6:9]
    res = linprog(np.zeros(m), A_eq=G[:, :6].T, b_eq=v[:6], A_ub=C @ G[:, 6:9].T, b_ub=C @ v[6:9] + 1e-11, bounds=(0, None), method="highs")
    return res.status == 0
st = collections.Counter()
trip = [(ip, i1, i2) for ip in range(len(Pm)) for i1 in range(len(MID12)) for i2 in range(len(MID22))]
if not (len(_a) > 6): trip = random.sample(trip, min(NS, len(trip)))
for ip, i1, i2 in trip:
    v = Pm[ip] @ A.mat(MID12[i1], ns[j], Wv) @ A.mat(MID22[i2], ns[j + 1], Wv)
    if np.abs(v).max() == 0: continue
    a = inside(v, False); b = a or inside(v, True); st[("in cone" if a else ("in cone + K" if b else "OUTSIDE"))] += 1
    if not b: st[("out", K12[i1], K22[i2])] += 1
print("  ", dict(st), flush=True)
if len(_a) > 6 and _a[6] == "diag":
    N12 = ["+".join(v[0] for v in vb) + ":" + "/".join("".join(map(str, x)) for x in ch) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 2]
    N22 = [vb[0][0] + ":" + "/".join("".join(map(str, x)) for x in ch) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 1]
    np.set_printoptions(linewidth=220, precision=4)
    for ip, i1, i2 in trip:
        v = Pm[ip] @ A.mat(MID12[i1], ns[j], Wv) @ A.mat(MID22[i2], ns[j + 1], Wv)
        if np.abs(v).max() == 0 or inside(v, True): continue
        v = v / np.abs(v).max(); m = len(G)
        # minimal t >= 0 with v + t e_kp(KP) in cone + K
        c = np.zeros(m + 1); c[-1] = 1
        Aeq = np.hstack([G[:, :6].T, np.zeros((6, 1))]); Aub = np.hstack([C @ G[:, 6:9].T, -C[:, 2:3]])
        res = linprog(c, A_eq=Aeq, b_eq=v[:6], A_ub=Aub, b_ub=C @ v[6:9], bounds=(0, None), method="highs")
        print("  OUT:", Pm[ip], N12[i1], N22[i2], "v =", v, "needed kp slack t =", res.x[-1] if res.status == 0 else res.message)
