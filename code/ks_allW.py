"""Numeric threshold W*(n) for a kinase on EVERY tier: smallest W above which every hull vertex value is >= 0, by
bisection; the minimum over letter sequences at fixed W uses a DP over 6-vectors pruned to the extreme points of their
convex hull (the rest is linear).  Usage: ks_allW.py n0,n1,...  (T = len)"""
import sys, pickle, itertools, numpy as np, sympy as sp
from scipy.spatial import ConvexHull
from ks_tletters import STATES, W, n
IDX = {s: i for i, s in enumerate(STATES)}
LET = pickle.load(open("ks_tletters_vert.pkl", "rb"))
def num_letters(typ, nv):
    out = []
    for Ld in LET[typ]:
        f = [(IDX[si], IDX[so], sp.lambdify(W, e.subs(n, nv))) for (si, so), e in Ld.items()]
        out.append(f)
    return out
def mats(fl, Wv):
    res = []
    for f in fl:
        M = np.zeros((6, 6))
        for i, j, g in f: M[i, j] = g(Wv)
        res.append(M)
    return np.unique(np.round(np.array(res), 12), axis=0)
def prune(V):
    V = np.unique(np.round(V, 10), axis=0)
    if len(V) <= 12: return V
    # affine span
    c = V.mean(0); U, s, Vt = np.linalg.svd(V - c, full_matrices=False); r = int((s > 1e-9 * max(1, s[0])).sum())
    if r == 0: return V[:1]
    P = (V - c) @ Vt[:r].T
    if r == 1: return V[[P[:, 0].argmin(), P[:, 0].argmax()]]
    try: h = ConvexHull(P, qhull_options="QJ")
    except Exception: return V
    return V[np.unique(h.vertices)]
def minval(ns, Wv, FL):
    T = len(ns); v = np.zeros((1, 6)); v[0, IDX[(0, 1, 0, 1)]] = 1
    for t in range(T):
        Ms = mats(FL[t], Wv)
        V = np.einsum("ai,mij->maj", v, Ms).reshape(-1, 6)
        v = prune(V) if t < T - 1 else V
    return v[:, IDX[(1, 1, 1, 1)]].min()
if __name__ == "__main__":
    ns = [int(x) for x in sys.argv[1].split(",")]; T = len(ns)
    FL = [num_letters("first" if t == 0 else ("last" if t == T - 1 else "mid"), ns[t]) for t in range(T)]
    lo, hi = 0.0, 1.0
    while minval(ns, hi, FL) < -1e-9: lo, hi = hi, hi * 2
    for _ in range(40):
        mid = (lo + hi) / 2
        if minval(ns, mid, FL) < -1e-9: lo = mid
        else: hi = mid
    print(f"ns = {ns}: W* ~ {hi:.6f}")
