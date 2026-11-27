"""Forward mechanism (Theorem 5) by positions: target T_f = u1 * x_B0 * x_P:A1 * x_P:B_m at the all-forward vertex combo
upstream rung 0 (1,0,-1), rungs i >= 1 (1,0,0)?  (tested variants), downstream rungs (1,0,0).  LP Newton-vertex test."""
import sys, pickle, itertools, numpy as np, sympy as sp
from scipy.optimize import linprog
from univ_coef import W, kap, pos
import rr_newton as R

def positions_combo(n, m, up, dn):
    P = {}; a = 0
    for i in range(n):
        D, al, be = up[i]; P[("A", i)] = a; P[("EA", i)] = a + al; P[("PA", i)] = a + be; a += D
    P["kappa"] = a; b = 0
    for k in range(m):
        D, ga, ep = dn[k]; P[("B", k)] = b; P[("KB", k)] = b + ga; P[("PB", k)] = b + ep; b += D
    P[("B", m)] = b
    return P

def run(n, m, up, dn, T, F):
    R.positions = lambda n_, m_: positions_combo(n_, m_, up, dn)
    sup = R.support(n, m, F)
    T = tuple(sorted(T))
    if T not in sup: print("target not in support"); return None
    vars_ = sorted({s for mono in sup for s in mono}); vi = {v: i for i, v in enumerate(vars_)}
    def vec(mono):
        x = np.zeros(len(vars_))
        for s in mono: x[vi[s]] += 1
        return x
    tv = vec(T); others = [mo for mo in sup if mo != T]
    A = np.hstack([np.array([-(tv - vec(mo)) for mo in others]), np.ones((len(others), 1))])
    c = np.zeros(len(vars_) + 1); c[-1] = -1
    res = linprog(c, A_ub=A, b_ub=np.zeros(len(others)), bounds=[(-1, 1)] * len(vars_) + [(None, 1)], method="highs")
    w = dict(zip(vars_, res.x[:-1]))
    print(f"({n},{m}): coef of T = {sup[T]}, delta = {-res.fun:.4f}; w(non -1) =", {k: round(v, 3) for k, v in w.items() if abs(v + 1) > 1e-6})
    return -res.fun

if __name__ == "__main__":
    F = pickle.load(open("univ_formulas.pkl", "rb"))
    for n, m in ((1, 1), (2, 2), (3, 2), (2, 4), (4, 3)):
        up = [(1, 0, -1)] + [(1, 0, -1)] * (n - 1); dn = [(1, 0, 0)] * m
        run(n, m, up, dn, [("u1", 0), ("B", 0), ("PA", 0), ("PB", m - 1)], F)
