"""Vectorised hull-threshold scan: W_hull(sizes) = smallest W >= 0 with all vertex values >= 0 (bisection on the min over all
vertex polynomials, coefficient arrays evaluated on the whole size grid at once); reports which vertex values are critical.
Usage: casc_hull_scan2.py hullV.pkl T NMAX"""
import sys, pickle, itertools, numpy as np, sympy as sp
W = sp.Symbol("W")
V = pickle.load(open(sys.argv[1], "rb")); T = int(sys.argv[2]); NMAX = int(sys.argv[3])
nsym = sp.symbols(f"n0:{T}", positive=True); loc = {str(s): s for s in nsym}; loc["W"] = W
keys = list(V); polys = [sp.Poly(sp.sympify(g, locals=loc), W) for g in keys]
deg = max(p.degree() for p in polys)
grid_all = np.array(list(itertools.product(range(1, NMAX + 1), repeat=T)), float)
CH = int(sys.argv[4]) if len(sys.argv) > 4 else 10**9
crit = {}; Wh_all = []
FN = [[(e, sp.lambdify(nsym, c, "numpy")) for (e,), c in zip(p.monoms(), p.coeffs())] for p in polys]
for c0 in range(0, len(grid_all), CH):
  grid = grid_all[c0:c0 + CH]
  C = np.zeros((len(polys), deg + 1, len(grid)))
  for k, fl in enumerate(FN):
      for e, f in fl: C[k, e] = np.broadcast_to(np.asarray(f(*grid.T), float), (len(grid),))
  def minval(Wv):   # Wv: array over grid
      P = np.stack([Wv ** e for e in range(deg + 1)])          # (deg+1, grid)
      vals = np.einsum("kdg,dg->kg", C, P)
      return vals.min(0), vals.argmin(0)
  lo = np.zeros(len(grid)); hi = np.full(len(grid), 1.0)
  while True:
      mv, _ = minval(hi)
      if (mv >= 0).all(): break
      hi = np.where(mv < 0, hi * 2, hi)
      if hi.max() > 1e7: raise SystemExit("unbounded")
  for _ in range(60):
      mid = (lo + hi) / 2; mv, _ = minval(mid)
      lo = np.where(mv < 0, mid, lo); hi = np.where(mv < 0, hi, mid)
  Wh = hi; _, arg = minval(Wh * (1 - 1e-9))
  for j, k in enumerate(arg): crit.setdefault(k, []).append(tuple(int(v) for v in grid[j]))
  Wh_all.append(Wh)
print(f"grid {len(grid_all)} sizes, {len(polys)} vertex values; critical: {len(crit)}")
for k, pts in sorted(crit.items(), key=lambda kv: -len(kv[1])):
    print(f"  {sp.factor(polys[k].as_expr())}   formulas {V[keys[k]][:3]}   wins at {len(pts)}, e.g. {pts[:4]}")
pickle.dump(dict(grid=grid_all, Wh=np.concatenate(Wh_all), crit={keys[k]: pts for k, pts in crit.items()}), open(sys.argv[1].replace(".pkl", f"_scan2_{NMAX}.pkl"), "wb"))
