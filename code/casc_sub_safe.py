"""Exact inductive bound for non-chain vertex values: for each value g that comes only from non-chain monomials, find a
proper sub-path [a, b] and an L-word w' (L = b - a + 1 < T) with all coefficients of g(K_w'(n_a..n_b) + t, n = 1 + m)
nonnegative (python-flint), i.e. g >= 0 above the sub-path form.  Values left over are saved for analysis (e.g. reversed
roots R_L of even sub-paths).  Usage: casc_sub_safe.py T formulas.pkl hullV.pkl [nproc]"""
import sys, pickle, time, sympy as sp, flint
from multiprocessing import Pool
from casc_grammar2 import words, ev
T = int(sys.argv[1]); F = pickle.load(open(sys.argv[2], "rb"))["formulas"]; VP = sys.argv[3]; NP = int(sys.argv[4]) if len(sys.argv) > 4 else 2
def occ(m): return tuple(sum(1 for v in m if v[0] != "u" and v[1] == t) for t in range(T))
chain = lambda o: all(o[t] == 1 for t in range(1, T - 1))
ctx = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)) + ("t",), "lex"); G = ctx.gens(); t = G[T]
ctxw = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)) + ("w",), "lex"); GW = ctxw.gens()
NSW = {f"n{i}": 1 + GW[i] for i in range(T)}; NSW["W"] = GW[T]
N = sp.symbols(f"n0:{T}"); NSF = {f"n{i}": 1 + G[i] for i in range(T)}
FORMS = []
for a in range(T):
    for b in range(a, T):
        if b - a + 1 == T: continue
        for w in words(b - a + 1): FORMS.append(((a, b, " ".join(w)), eval(str(sp.expand(ev(w, list(N[a:b + 1])))).replace("^", "**"), {}, dict(NSF)) + 0 * t))
order = list(range(len(FORMS))); POW = [[1 + 0 * t] for _ in FORMS]
def powk(j, d):
    while len(POW[j]) <= d: POW[j].append(POW[j][-1] * (FORMS[j][1] + t))
    return POW[j][d]
def work(k):
    P = eval(k, {}, dict(NSW))
    if not isinstance(P, flint.fmpz_mpoly): P = P + 0 * GW[0]
    byd = {}
    for e, c in P.to_dict().items(): byd.setdefault(e[T], {})[tuple(e[:T]) + (0,)] = c
    C = {dd: ctx.from_dict(v) for dd, v in byd.items()}
    for pos, j in enumerate(order):
        p = 0 * t
        for dd, cd in C.items(): p += cd * powk(j, dd)
        if all(c >= 0 for c in p.coeffs()):
            order.insert(0, order.pop(pos)); return k, j
    return k, None
if __name__ == "__main__":
    V = pickle.load(open(VP, "rb"))
    todo = sorted(k for k, ids in V.items() if not any(chain(occ(F[i][0])) for i in ids))
    print(f"T = {T}: {len(todo)} non-chain values; {len(FORMS)} sub-path word forms", flush=True); t0 = time.time()
    cnt = {}; rest = []
    with Pool(NP) as pool:
        for i, (k, j) in enumerate(pool.imap_unordered(work, todo, chunksize=200)):
            key = None if j is None else FORMS[j][0][2].count(" ") + 1
            cnt[key] = cnt.get(key, 0) + 1
            if j is None: rest.append(k)
            if i % 10000 == 0: print(i, f"{time.time()-t0:.0f}s", flush=True)
    print("settled by a sub-path word of length:", dict(sorted(cnt.items(), key=str)), f"remaining {len(rest)} ({time.time()-t0:.0f}s)")
    pickle.dump(rest, open(VP.replace("_hullV.pkl", "_subsafe_rest.pkl"), "wb"))
    for k in rest[:8]: print("   ", k[:200])
