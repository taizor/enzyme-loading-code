"""Fast numeric W_hull for many vertex values: vectorized evaluation (numpy) + bisection on W.
W_hull(size) = inf{W0 : every vertex value >= 0 on a grid W >= W0} approximated by bisection of
g(W) = min_v value_v(W)/scale_v (the scan assumes the set {g < 0} is bounded above -- leading coefficients > 0).
Reports the critical values (most negative just below W_hull) factored.  Usage: ksp_fastscan.py formulas.pkl sizes..."""
import sys, pickle, time, numpy as np, flint, sympy as sp
path = sys.argv[1]; T = pickle.load(open(path, "rb"))["T"]
V = list(pickle.load(open(path.replace(".pkl", "_V.pkl"), "rb")))
cache = path.replace(".pkl", "_terms.npz")
try:
    z = np.load(cache, allow_pickle=True); idx, coef, ex = z["idx"], z["coef"], z["ex"]
except FileNotFoundError:
    ctx = flint.fmpz_mpoly_ctx.get(tuple(f"n{t}" for t in range(T)) + ("W",), "lex"); G = ctx.gens()
    env = {f"n{t}": G[t] for t in range(T)}; env["W"] = G[T]
    I, C, E = [], [], []; t0 = time.time()
    for k, v in enumerate(V):
        p = eval(v.replace("^", "**"), {}, dict(env))
        if not isinstance(p, flint.fmpz_mpoly): continue
        for e, c in p.to_dict().items(): I.append(k); C.append(float(int(c))); E.append(e)
        if k % 100000 == 0: print(f"   parsed {k} ({time.time()-t0:.0f}s)", flush=True)
    idx, coef, ex = np.array(I), np.array(C), np.array(E, dtype=np.int8)
    np.savez(cache, idx=idx, coef=coef, ex=ex)
nV = len(V)
def evalall(size, W):
    base = np.array(list(size) + [W], dtype=float)
    lg = (ex * np.log(base)).sum(axis=1)
    term = coef * np.exp(lg)
    val = np.bincount(idx, weights=term, minlength=nV)
    scale = np.bincount(idx, weights=np.abs(term), minlength=nV) + 1e-300
    return val / scale
def whull(size):
    lo, hi = 0.5, 10.0
    while evalall(size, hi).min() < -1e-12: lo, hi = hi, hi * 2
    for _ in range(60):
        mid = (lo + hi) / 2
        if evalall(size, mid).min() < -1e-12: lo = mid
        else: hi = mid
    r = evalall(size, lo * (1 - 1e-9)); k = int(np.argmin(r))
    return hi, k
if __name__ == "__main__":
    W = sp.Symbol("W"); loc = {f"n{t}": sp.Symbol(f"n{t}") for t in range(T)}; loc["W"] = W
    for s in sys.argv[2:]:
        size = tuple(int(x) for x in s.split(",")); t0 = time.time(); w, k = whull(size)
        print(f"{size}: W_hull ~ {w:.9g}  critical value #{k}: {sp.factor(sp.sympify(V[k].replace('^','**'), locals=loc))}  ({time.time()-t0:.1f}s)", flush=True)
