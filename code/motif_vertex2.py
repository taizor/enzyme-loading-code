"""Vectorised version: min over vertex combos and coefficients of c(W) for given W; threshold by grid + bisection."""
import sys, pickle, itertools, time, sympy as sp_, numpy as np
W = sp_.Symbol("W")
FWD = [(0, 0, -1), (1, 0, -1), (1, 1, -1), (1, 0, 0), (1, 1, 0)]
BWD = [(0, 0, -1), (-1, 0, -1), (-1, -1, -1), (-1, 0, -2), (-1, -1, -2)]
def load(nu, nd):
    _, _, conc, terms = pickle.load(open(f"cache_motifcoef_{nu}_{nd}.pkl", "rb"))
    groups = [sp_.symbols(f"D{i} al{i} be{i}") for i in range(nu)] + [sp_.symbols(f"E{k} ga{k} ep{k}") for k in range(nd)]
    allv = [v for g in groups for v in g]
    loc = {str(v): v for v in allv}; loc["W"] = W
    cs = [sp_.sympify(c, locals=loc) for _, c in terms]
    bad = 0
    for c in cs:
        P = sp_.Poly(c, *allv)
        for g in groups:
            ix = [allv.index(v) for v in g]
            if any(sum(m[i] for i in ix) > 1 for m in P.monoms()): bad += 1; break
    uniq = list({sp_.srepr(c): c for c in cs}.values())
    F = sp_.lambdify([W] + allv, uniq, "numpy")
    return conc, terms, allv, uniq, F, bad
def minval(F, Wv, V):
    out = F(Wv, *V.T)
    return min(np.min(np.broadcast_to(np.asarray(o, float), (V.shape[0],))) for o in out)
def thresh(F, V, hi=20.0):
    grid = np.linspace(0.05, hi, 400); neg = [w for w in grid if minval(F, w, V) < -1e-12]
    if not neg: return 0.0
    lo, up = max(neg), max(neg) + grid[1] - grid[0]
    if minval(F, up, V) < -1e-12: return float("inf")
    for _ in range(60):
        mid = (lo + up) / 2
        if minval(F, mid, V) < -1e-12: lo = mid
        else: up = mid
    return up
if __name__ == "__main__":
    nu, nd = int(sys.argv[1]), int(sys.argv[2]); t0 = time.time()
    conc, terms, allv, uniq, F, bad = load(nu, nd)
    print(f"({nu},{nd}): {len(terms)} monomials, {len(uniq)} distinct coefficients, non-multi-affine: {bad} ({time.time()-t0:.0f}s)", flush=True)
    tot = 0
    for pat in itertools.product((1, -1), repeat=nu + nd):
        boxes = [FWD if s > 0 else BWD for s in pat]
        V = np.array([[v for vert in combo for v in vert] for combo in itertools.product(*boxes)], float)
        th = thresh(F, V); tot = max(tot, th)
        print(f"   pattern {pat}: W*_coef = {th:.6f}", flush=True)
    print(f"== ({nu},{nd}) all directions: W*_coef = {tot:.6f}  ({time.time()-t0:.0f}s)", flush=True)
