"""Normalised search: R(z) = sum c_m x^m / sum |c_m| x^m for the moment polynomial at numeric positions (vertex combo),
x = exp(z), z in [-12, 12]; negative R => wrong-sign states with all loadings <= 1/W (exact polynomial identity)."""
import sys, pickle, itertools, numpy as np, sympy as sp_
from scipy.optimize import minimize
from motif_vertex2 import load
nu, nd, Wv = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
combo = [tuple(float(v) for v in t.split(",")) for t in sys.argv[4].split(";")]
conc, terms, allv, uniq, F, bad = load(nu, nd)
loc = {str(v): v for v in allv}; Ws = sp_.Symbol("W"); loc["W"] = Ws
sub = {v: val for v, val in zip(allv, [x for c in combo for x in c])}; sub[Ws] = Wv
mons = np.array([m for m, _ in terms], float)
cf = np.array([float(sp_.sympify(c, locals=loc).subs(sub)) for _, c in terms])
print(f"{len(cf)} monomials, negative coefficients: {(cf < -1e-12).sum()}")
def R(z):
    lx = mons @ z; lx -= lx.max(); t = np.exp(lx)
    return (cf * t).sum() / (np.abs(cf) * t).sum()
rng = np.random.default_rng(1); best = (1, None)
for k in range(300):
    z0 = rng.uniform(-6, 6, len(conc))
    res = minimize(R, z0, method="L-BFGS-B", bounds=[(-25, 25)] * len(conc))
    if res.fun < best[0]: best = (res.fun, res.x)
print(f"min normalised value at W = {Wv}: {best[0]:+.6f}")
if best[0] < 0:
    z = best[1]; lx = mons @ z; i = np.argsort(-(lx + np.log(np.abs(cf) + 1e-300)))[:5]
    for j in i: print("   dominant:", "*".join(conc[k] + (f"^{int(e)}" if e > 1 else "") for k, e in enumerate(mons[j]) if e), f"coef {cf[j]:+.3f}")
    np.save("hunt_best_z.npy", z)
