"""Fast hull-threshold scan (symengine Lambdify): coefficient arrays in W are recovered by evaluating each vertex value on the
size grid at DEG+1 values of W and solving the Vandermonde system (exact for integer data up to rounding).
Usage: casc_hull_scan3.py hullV.pkl T NMAX [chunk]"""
import sys, pickle, itertools, time, numpy as np, symengine as se, sympy as sp
V = pickle.load(open(sys.argv[1], "rb")); T = int(sys.argv[2]); NMAX = int(sys.argv[3]); CH = int(sys.argv[4]) if len(sys.argv) > 4 else 64
t0 = time.time()
syms = [se.Symbol(f"n{t}") for t in range(T)] + [se.Symbol("W")]
keys = list(V); exprs = [se.sympify(k) for k in keys]
DEG = 6; Wpts = np.arange(1, DEG + 2, dtype=float)
Vand = np.vander(Wpts, DEG + 1, increasing=True); Vinv = np.linalg.inv(Vand)
grid_all = np.array(list(itertools.product(range(1, NMAX + 1), repeat=T)), float)
print(f"{len(keys)} vertex values parsed ({time.time()-t0:.0f}s)", flush=True)
BLK = 4000
FNS = [se.Lambdify(syms, exprs[b0:b0 + BLK]) for b0 in range(0, len(exprs), BLK)]
print(f"lambdified ({time.time()-t0:.0f}s)", flush=True)
crit = {}; Wh_all = []
for c0 in range(0, len(grid_all), CH):
    grid = grid_all[c0:c0 + CH]; G = len(grid)
    # inputs: for each W point and grid point
    pts = np.concatenate([np.hstack([grid, np.full((G, 1), w)]) for w in Wpts])   # ((DEG+1)*G, T+1)
    C = np.zeros((len(exprs), DEG + 1, G))
    for bi, b0 in enumerate(range(0, len(exprs), BLK)):
        f = FNS[bi]
        vals = np.asarray(f(pts)).reshape(DEG + 1, G, -1)   # (Wpts, G, block)
        coeffs = np.einsum("ew,wgk->keg", Vinv, vals)
        C[b0:b0 + BLK] = np.rint(coeffs)
    def minval(Wv):
        P = np.stack([Wv ** e for e in range(DEG + 1)]); v = np.einsum("kdg,dg->kg", C, P); return v.min(0), v.argmin(0)
    lo = np.zeros(G); hi = np.ones(G)
    while True:
        mv, _ = minval(hi)
        if (mv >= 0).all(): break
        hi = np.where(mv < 0, hi * 2, hi)
    for _ in range(60):
        mid = (lo + hi) / 2; mv, _ = minval(mid); lo = np.where(mv < 0, mid, lo); hi = np.where(mv < 0, hi, mid)
    _, arg = minval(hi * (1 - 1e-9)); Wh_all.append(hi)
    for j, k in enumerate(arg): crit.setdefault(k, []).append(tuple(int(v) for v in grid[j]))
    print(f"chunk {c0}: done ({time.time()-t0:.0f}s)", flush=True)
print(f"grid {len(grid_all)} sizes, {len(keys)} vertex values; critical: {len(crit)}")
for k, pts in sorted(crit.items(), key=lambda kv: -len(kv[1])):
    print(f"  {sp.factor(sp.sympify(keys[k]))}   formulas {V[keys[k]][:3]}   wins at {len(pts)}, e.g. {pts[:4]}")
pickle.dump(dict(grid=grid_all, Wh=np.concatenate(Wh_all), crit={keys[k]: pts for k, pts in crit.items()}), open(sys.argv[1].replace(".pkl", f"_scan3_{NMAX}.pkl"), "wb"))
