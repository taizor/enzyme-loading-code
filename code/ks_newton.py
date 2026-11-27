"""Unsafe side for a gencert module at loading 1/w: in every flux-sign pattern, find wrong-signed monomials of the
certificate polynomial that are VERTICES of its Newton polytope (LP: a weight vector y with y.(m* - m) >= 1 for every other
monomial m of that pattern).  A wrong-signed Newton vertex gives, along the monomial curve, steady states with the wrong
determinant sign at loading <= 1/w (monomials carrying u_E have loading strictly below the bound).
Also reports the coefficient of that monomial at several w (it should vanish exactly at the critical weight).
Usage: ks_newton.py module w [w2 w3 ...]"""
import sys, numpy as np
from scipy.optimize import linprog
from gencert import cert, MODULES
name = sys.argv[1]; ws = [float(x) for x in sys.argv[2:]]; conv = MODULES[name]
FOUND = {}
def vertex(target, monos, vars_):
    idx = {v: i for i, v in enumerate(vars_)}
    def vec(m):
        x = np.zeros(len(vars_))
        for v, e in m: x[idx[v]] += e
        return x
    t = vec(target); D = np.array([t - vec(m) for m in monos if m != target])
    res = linprog(np.zeros(len(vars_)), A_ub=-D, b_ub=-np.ones(len(D)), bounds=[(None, None)] * len(vars_), method="highs")
    return res.status == 0
def hook_find(sigma, poly, rank):
    wrong = sorted([(m, v) for m, v in poly.items() if (-1) ** rank * v < 0], key=lambda kv: kv[1])
    vars_ = sorted({v for m in poly for v, _ in m}); monos = list(poly)
    for m, v in wrong[:60]:
        if vertex(m, monos, vars_): FOUND[sigma] = m; break
    print(f"  sigma {tuple(int(x) for x in sigma)}: {len(wrong)} wrong; Newton-vertex wrong monomial: {FOUND.get(sigma)}", flush=True)
    return len(wrong)
w0 = ws[0]; bad, npat, nm, nt = cert(conv, (), {f"{E}:{S}": w0 for E, S, _ in conv}, hook=hook_find)
print(f"{name} at w = {w0}: {bad} wrong-signed monomials; patterns with a wrong Newton vertex: {len(FOUND)}", flush=True)
for w in ws[1:]:
    vals = {}
    def hook_val(sigma, poly, rank):
        if sigma in FOUND: vals[sigma] = (-1) ** rank * poly.get(FOUND[sigma], 0.0)
        return sum(1 for v in poly.values() if (-1) ** rank * v < 0)
    cert(conv, (), {f"{E}:{S}": w for E, S, _ in conv}, hook=hook_val)
    print(f"  w = {w}: coefficients of the found vertices: " + ", ".join(f"{v:.6g}" for v in vals.values()), flush=True)
