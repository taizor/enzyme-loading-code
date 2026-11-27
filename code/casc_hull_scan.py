"""Which hull vertex values ever set W_hull?  Grid scan over sizes (n_t <= NMAX).  Usage: casc_hull_scan.py hullV.pkl T NMAX"""
import sys, pickle, itertools, numpy as np, sympy as sp
W = sp.Symbol("W")
V = pickle.load(open(sys.argv[1], "rb")); T = int(sys.argv[2]); NMAX = int(sys.argv[3])
nsym = sp.symbols(f"n0:{T}", positive=True)
loc = {str(s): s for s in nsym}; loc["W"] = W
polys = [(sp.sympify(g, locals=loc), ids) for g, ids in V.items()]
grid = list(itertools.product(range(1, NMAX + 1), repeat=T))
G = np.array(grid, float)
best = np.zeros(len(grid)); arg = [None] * len(grid)
for k, (g, ids) in enumerate(polys):
    P = sp.Poly(g, W); co = P.all_coeffs(); deg = P.degree()
    if deg <= 0: continue
    fs = [sp.lambdify(nsym, c, "numpy") for c in co]
    C = np.array([np.broadcast_to(np.asarray(f(*G.T), float), (len(grid),)) for f in fs]).T
    for j in range(len(grid)):
        if C[j, 0] < 0: best[j] = np.inf; arg[j] = k; continue
        r = np.roots(C[j]); r = r[(np.abs(r.imag) < 1e-9) & (r.real > 0)].real
        for x in r:
            if np.polyval(C[j], x * (1 - 1e-9)) < 0 and x > best[j] + 1e-9: best[j] = x; arg[j] = k
crit = {}
for j, k in enumerate(arg):
    if k is not None: crit.setdefault(k, []).append(grid[j])
print(f"grid {len(grid)} sizes; critical vertex values: {len(crit)}")
for k, pts in sorted(crit.items(), key=lambda kv: -len(kv[1])):
    print(f"  {sp.factor(polys[k][0])}   formulas {polys[k][1][:3]}   wins at {len(pts)} sizes, e.g. {pts[:4]}")
pickle.dump(dict(grid=grid, best=best, arg=arg, crit={k: polys[k] for k in crit}), open(sys.argv[1].replace(".pkl", f"_scan{NMAX}.pkl"), "wb"))
