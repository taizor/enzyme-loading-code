"""5-tier safe side, exact and fast (python-flint fmpz_mpoly): for every hull vertex value g(n, W) find a candidate K among the
linear roots of the critical forms with all coefficients of g(K(1+m) + t, 1+m) >= 0  (m_i = n_i - 1 >= 0, t = W - K >= 0).
Same test as casc_T5_safe.py (symengine), ~100x faster; agreement checked on the first 300 values.
Usage: casc_T5_safe_flint.py [hullV.pkl] [scan.pkl] [T]"""
import sys, pickle, time, sympy as sp, flint
from multiprocessing import Pool
VP = sys.argv[1] if len(sys.argv) > 1 else "casc_T5_PPPPP_hullV.pkl"; SP = sys.argv[2] if len(sys.argv) > 2 else "casc_T5_PPPPP_hullV_scan3_4.pkl"
T = int(sys.argv[3]) if len(sys.argv) > 3 else 5
V = pickle.load(open(VP, "rb")); sc = pickle.load(open(SP, "rb"))
N = sp.symbols(f"n0:{T}"); Ws = sp.Symbol("W"); loc = {f"n{i}": N[i] for i in range(T)}; loc["W"] = Ws
CANDS = []
for g in sc["crit"]:
    for r in sp.solve(sp.sympify(g, locals=loc), Ws):
        r = sp.expand(r)
        if r.is_polynomial(*N) and sp.Poly(r, *N).total_degree() >= 1: CANDS.append(r)
CANDS = list({str(c): c for c in CANDS}.values())
ctx = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)) + ("t",), "lex"); G = ctx.gens(); t = G[T]
NS = [1 + G[i] for i in range(T)]
def to_flint(expr, Wsub):
    P = sp.Poly(expr, *N, Ws); out = 0 * t
    for mon, c in P.terms():
        term = int(c) + 0 * t
        for i in range(T):
            if mon[i]: term *= NS[i] ** mon[i]
        if mon[T]: term *= Wsub ** mon[T]
        out += term
    return out
KS = [to_flint(c, 0) for c in CANDS]
def work(k):
    g = sp.sympify(k, locals=loc)
    for j, K in enumerate(KS):
        p = to_flint(g, K + t)
        if all(c >= 0 for c in p.coeffs()): return k, j
    return k, None
if __name__ == "__main__":
    print("candidates:", [sp.factor(c) for c in CANDS], flush=True)
    t0 = time.time(); cnt = {}; rest = []
    with Pool(2) as pool:
        for i, (k, j) in enumerate(pool.imap_unordered(work, sorted(V), chunksize=100)):
            cnt[j] = cnt.get(j, 0) + 1
            if j is None: rest.append(k)
            if i % 10000 == 0: print(i, cnt, f"{time.time()-t0:.0f}s", flush=True)
    print(f"{len(V)} vertex values: {cnt}; remaining {len(rest)} ({time.time()-t0:.0f}s)")
    pickle.dump((CANDS, rest, cnt), open(VP.replace("_hullV.pkl", "_rest_flint.pkl"), "wb"))
