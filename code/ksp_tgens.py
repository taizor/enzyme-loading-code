"""Cone generators of the vertex letters (ksp_vletters.pkl) by LP at sample points (n, W) with W >= 2n - 1: a letter is
kept when it is not a nonnegative combination of the others at some sample.  Prints the union of kept letters per tier type.
Usage: ksp_tgens.py typ"""
import sys, pickle, numpy as np, sympy as sp, random
from scipy.optimize import linprog
import ksp_tletters as TL
typ = sys.argv[1]
LET = pickle.load(open("ksp_vletters.pkl", "rb"))[typ]; IDX = {s: i for i, s in enumerate(TL.STATES)}
W, n = sp.symbols("W n")
F = [[(IDX[si] * 20 + IDX[so], sp.lambdify((n, W), e, "math")) for (si, so), e in Lt.items()] for Lt, _ in LET]
def vecs(nv, Wv):
    V = np.zeros((len(F), 400))
    for k, ents in enumerate(F):
        for j, f in ents: V[k, j] = f(nv, Wv)
    return V
def extreme(V, tol=1e-9):
    X = V / np.linalg.norm(V, axis=1)[:, None]; keep = []
    for k in range(len(X)):
        others = [j for j in range(len(X)) if j != k and not np.allclose(X[j], X[k], atol=1e-12)]
        # duplicates (same ray): keep the lowest index only
        if any(np.allclose(X[j], X[k], atol=1e-12) for j in range(k)): continue
        A = X[others].T
        res = linprog(np.zeros(len(others)), A_eq=A, b_eq=X[k], bounds=(0, None), method="highs")
        if not (res.status == 0 and np.abs(A @ res.x - X[k]).max() < tol): keep.append(k)
    return set(keep)
random.seed(1); union = set(); pts = [(1, 1.0), (1, 3.0), (1, 50.0), (2, 3.0), (2, 7.0), (3, 5.0), (3, 40.0), (5, 9.0), (5, 200.0), (8, 15.0)]
for nv, Wv in pts:
    K = extreme(vecs(nv, Wv)); union |= K
    print(f"{typ}: n = {nv}, W = {Wv}: {len(K)} extreme letters, union {len(union)}", flush=True)
pickle.dump(sorted(union), open(f"ksp_tgens_{typ}.pkl", "wb"))
