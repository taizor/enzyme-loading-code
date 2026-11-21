"""Two-tier tails (tiers L-1, L) seen from a level-1 state at cut L-2: vectors s = M_{L-1} M_L e_final restricted to the
nine level-1 states (U: f,e1,e2; K: c,d1,d2; P: p,q1,q2).  Cone generators at sample points (b = n_{L-1}, c = n_L, W).
Usage: ksp_tails.py"""
import pickle, numpy as np, sympy as sp
from scipy.optimize import linprog
import ksp_tletters as TL
LET = pickle.load(open("ksp_vletters.pkl", "rb")); IDX = {s: i for i, s in enumerate(TL.STATES)}
W, n = sp.symbols("W n")
L1 = [(0,0,1,0,0,1), (0,0,1,1,0,0), (0,0,1,0,1,0), (1,0,0,0,0,1), (1,0,0,1,0,0), (1,0,0,0,1,0), (0,1,0,0,0,1), (0,1,0,1,0,0), (0,1,0,0,1,0)]
I1 = [IDX[s] for s in L1]
FUN = {typ: [[(IDX[si], IDX[so], sp.lambdify((n, W), e, "math")) for (si, so), e in Lt.items()] for Lt, _ in LET[typ]] for typ in ("mid", "last")}
def mats(typ, nv, Wv):
    out = []
    for ents in FUN[typ]:
        M = np.zeros((20, 20))
        for i, j, f in ents: M[i, j] = f(nv, Wv)
        out.append(M)
    return out
def extreme(V, tol=1e-9):
    X = V / np.linalg.norm(V, axis=1)[:, None]
    _, first = np.unique(np.round(X, 10), axis=0, return_index=True); X = X[first]; ids = first
    keep = np.ones(len(X), bool)
    for k in range(len(X)):
        others = np.where(keep)[0]; others = others[others != k]
        r = linprog(np.zeros(len(others)), A_eq=X[others].T, b_eq=X[k], bounds=(0, None), method="highs")
        if r.status == 0 and np.abs(X[others].T @ r.x - X[k]).max() < tol: keep[k] = False
    return ids[keep]
if __name__ == "__main__":
    for b, c, Wv in ((1, 1, 30.0), (2, 3, 80.0), (3, 1, 50.0), (2, 2, 500.0)):
        S = []; prov = []
        for i, M1 in enumerate(mats("mid", b, Wv)):
            for j, M2 in enumerate(mats("last", c, Wv)):
                s = (M1 @ M2[:, IDX[TL.FINAL]])[I1]
                if np.abs(s).max() > 0: S.append(s); prov.append((i, j))
        S = np.array(S); ext = extreme(S)
        print(f"b = {b}, c = {c}, W = {Wv}: {len(S)} nonzero tails, {len(ext)} cone generators", flush=True)
        pickle.dump([prov[k] for k in ext], open(f"ksp_tails_ext_{b}_{c}.pkl", "wb"))
