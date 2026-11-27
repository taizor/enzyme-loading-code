"""Memory-light size scan from saved vertex values (<pkl>_V.pkl, made by kshare_scan.py).
Each vertex value is parsed once into a flint polynomial in (n0..n_{T-1}, W); for every size the largest real root in W
over all values is W_hull, and the value attaining it is recorded.  Same size sample as kshare_scan.py.
Usage: kshare_scan2.py formulas.pkl N [nrandom]"""
import sys, itertools, pickle, time, random, numpy as np, sympy as sp, flint
path = sys.argv[1]; N = int(sys.argv[2]); NR = int(sys.argv[3]) if len(sys.argv) > 3 else 0
T = pickle.load(open(path, "rb"))["T"]
V = pickle.load(open(path.replace(".pkl", "_V.pkl"), "rb"))
ctx = flint.fmpz_mpoly_ctx.get(tuple(f"n{t}" for t in range(T)) + ("W",), "lex"); G = ctx.gens()
env = {f"n{t}": G[t] for t in range(T)}; env["W"] = G[T]
t0 = time.time(); P = []
for v in V:
    p = eval(v.replace("^", "**"), {}, dict(env))
    if isinstance(p, flint.fmpz_mpoly) and p.degrees()[T] > 0:
        byd = {}
        for e, c in p.to_dict().items(): byd.setdefault(e[T], []).append((e[:T], int(c)))
        P.append((v, byd))
print(f"{path}: {len(V)} vertex values, {len(P)} depend on W (parsed in {time.time()-t0:.0f}s)", flush=True)
random.seed(1)
sizes = list(itertools.product(range(1, min(N, 3) + 1), repeat=T))
sizes += [tuple(random.randint(1, N) for _ in range(T)) for _ in range(NR)]
sizes += [tuple(N if u == v else 1 for u in range(T)) for v in range(T)]
crit = {}; res = {}
for size in dict.fromkeys(sizes):
    best = -1e18; arg = None
    for v, byd in P:
        dmax = max(byd); co = [0.0] * (dmax + 1)
        for dd, terms in byd.items():
            s = 0
            for e, c in terms:
                x = c
                for t in range(T):
                    if e[t]: x *= size[t] ** e[t]
                s += x
            co[dmax - dd] = float(s)
        while len(co) > 1 and co[0] == 0: co = co[1:]
        if len(co) < 2: continue
        rr = [z.real for z in np.roots(co) if abs(z.imag) < 1e-7 * max(1, abs(z))]
        if rr and max(rr) > best + 1e-9: best = max(rr); arg = v
    res[size] = best; crit.setdefault(arg, []).append(size)
    print(f"   {size}: W_hull = {best:.6g}", flush=True)
pickle.dump(res, open(path.replace(".pkl", f"_scan{N}.pkl"), "wb"))
W = sp.Symbol("W"); loc = {f"n{t}": sp.Symbol(f"n{t}") for t in range(T)}; loc["W"] = W
print(f"scan n <= {N}: {len(res)} sizes; critical vertex values: {len(crit)} ({time.time()-t0:.0f}s)")
for v, sz in sorted(crit.items(), key=lambda kv: -len(kv[1])):
    print(f"   {len(sz):5d} sizes, e.g. {sz[0]}: {sp.factor(sp.sympify(v, locals=loc))}")
