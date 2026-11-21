"""Which directions of the support of S occur?  For level-2 left vectors l = p R_j (p an extreme ray of the single-variable
prefix cone at cut j-1, R_j a generator rise letter; j = 0: two-variable first letters) and last columns c, the dead part
contributes lam_l.lam_c + rho_c (G kp_l + kappa_l^perp.V); its minimum over S is -sigma(d), d = -rho_c (kp_l; -pt_l, kt_l)
(KU and PU parts separately).  Classifies d against Lemma 113: gamma mixed or same sign, sign(beta) (-1)^k, size of |beta|.
Usage: ksp_sdirs.py n0,..,nL j [fac]"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "1,1", "1"]
import numpy as np, collections
from scipy.optimize import linprog
import ksp_risej_dec2 as D
A, B = D.A, D.B
ns = [int(v) for v in _a[1].split(",")]; j = int(_a[2]); fac = float(_a[3]) if len(_a) > 3 else 1.0
L = len(ns) - 1; Wv = fac * A.wstar(ns); k = L - 1 - j
def rays(V):
    V = V[np.abs(V).max(1) > 0]; X = V / np.abs(V).max(1)[:, None]; X = np.unique(np.round(X, 12), axis=0); alive = np.ones(len(X), bool)
    for i in range(len(X)):
        alive[i] = False; G = X[alive]
        if linprog(np.zeros(len(G)), A_eq=G.T, b_eq=X[i], bounds=(0, None), method="highs").status != 0: alive[i] = True
    return X[alive]
cols = np.zeros((len(B.GEN2F), 9))
for c, ents in enumerate(B.GEN2F):
    for jj, f in ents: cols[c, jj] = f(ns[L], Wv)
if j == 0: Lft = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in B.FIRST2])
else:
    P = rays(np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in D.FIRST]))
    for t in range(1, j): P = rays(np.vstack([P @ A.mat(e, ns[t], Wv) for e in D.MID]))
    Lft = np.vstack([P @ A.mat(e, ns[j], Wv) for e in B.MID12])
Lft = Lft[np.abs(Lft).max(1) > 0]
st = collections.Counter()
for l in Lft:
    for off in (0, 3):
        kt, pt, kp = l[off:off + 3]
        if abs(kt) + abs(pt) + abs(kp) == 0: continue
        for c in cols:
            rho = c[off + 2]
            if rho == 0: continue
            d = -rho * np.array([kp, -pt, kt]); be, g1, g2 = d
            if g1 == 0 and g2 == 0: st[("gamma = 0",)] += 1; continue
            mixed = g1 * g2 <= 0; M, m = max(abs(g1), abs(g2)), min(abs(g1), abs(g2))
            side = "beta = 0" if be == 0 else ("lemma side" if be * (-1) ** k > 0 else "other side")
            size = "|beta| >= 2M - m" if abs(be) >= 2 * M - m else "|beta| small"
            st[("mixed" if mixed else "same sign", side, size if mixed else ("|beta| >= M" if abs(be) >= M else "|beta| < M"))] += 1
tot = sum(st.values())
print(f"n = {ns}, j = {j} (k = {k} suffix tiers), W = {fac} W*: {len(Lft)} left vectors, {tot} (row, column) directions")
for key, v in sorted(st.items(), key=lambda kv: -kv[1]): print(f"   {v:7d}  {100 * v / tot:5.1f}%  {key}")
