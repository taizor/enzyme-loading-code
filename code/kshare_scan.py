"""Hull vertex values and size scan for kinase sharing (formulas from kshare_univ.py).
Hull: every species of tier t (and kappa_t) independently at a vertex of the tier's region:
  m_t = 1: {0, n_t};  m_t = 2: the triangle {(0,0), (n_t,0), (0,n_t)}  (all positions are relative: translation invariance).
Vertex values are deduplicated (symbolic in W, n0..n_{T-1}) and saved to <pkl>_V.pkl; the scan reports, for every size
up to N, W_hull and the vertex value attaining it, then the list of critical vertex values (factored).
Usage: kshare_scan.py formulas.pkl N [nproc] [nrandom]  (sizes: all <= 3, nrandom random <= N, one tier = N)"""
import sys, itertools, pickle, os, time, numpy as np, sympy as sp, symengine as se
from multiprocessing import Pool
path = sys.argv[1]; N = int(sys.argv[2]); NP = int(sys.argv[3]) if len(sys.argv) > 3 else 2
d = pickle.load(open(path, "rb")); T, m = d["T"], d["m"]; F = d["formulas"]
nS = [se.Symbol(f"n{t}") for t in range(T)]
def corners(t):
    n = nS[t]
    return [(0,), (n,)] if m[t] == 1 else [(0, 0), (n, 0), (0, n)]
def groups(e):
    g = {}
    for s in e.free_symbols:
        st = str(s)
        if st == "W": continue
        head, j = st.rsplit("_", 1)
        t = int(head[1:].split("_")[0]) if st[0] == "k" else int(head.split("_")[0][-1])
        g.setdefault((head, t), {})[int(j)] = s
    return g
def work(item):
    i, c = item; e = se.sympify(c); g = sorted(groups(e).items(), key=lambda kv: str(kv[0])); out = set()
    for ch in itertools.product(*[corners(t) for (h, t), _ in g]):
        sub = {}
        for ((h, t), syms), pt in zip(g, ch):
            for j, s in syms.items(): sub[s] = pt[j]
        v = se.expand(e.subs(sub))
        if v != 0: out.add(str(v))
    return i, out
if __name__ == "__main__":
    t0 = time.time(); VP = path.replace(".pkl", "_V.pkl")
    if os.path.exists(VP): V = pickle.load(open(VP, "rb"))
    else:
        V = {}
        with Pool(NP) as pool:
            for i, out in pool.imap_unordered(work, [(i, c) for i, (_, c) in enumerate(F)], chunksize=20):
                for v in out: V.setdefault(v, []).append(i)
        pickle.dump(V, open(VP, "wb"))
    print(f"{path}: {len(F)} formulas, {len(V)} distinct vertex values ({time.time()-t0:.0f}s)", flush=True)
    if N == 0: sys.exit(0)   # build-only mode: scan with kshare_scan2.py
    W = sp.Symbol("W"); ns = sp.symbols(f"n0:{T}")
    loc = {f"n{t}": ns[t] for t in range(T)}; loc["W"] = W
    polys = []
    for v in V:
        e = sp.sympify(v, locals=loc)
        if e.has(W): polys.append((v, [sp.lambdify(ns, c) for c in sp.Poly(e, W).all_coeffs()]))
    crit = {}; res = {}
    import random; random.seed(1)
    sizes = list(itertools.product(range(1, min(N, 3) + 1), repeat=T))
    sizes += [tuple(random.randint(1, N) for _ in range(T)) for _ in range(int(sys.argv[4]) if len(sys.argv) > 4 else 0)]
    sizes += [tuple(N if u == v else 1 for u in range(T)) for v in range(T)]
    for size in dict.fromkeys(sizes):
        best = -1e18; arg = None; second = -1e18
        for v, cs in polys:
            co = [float(f(*size)) for f in cs]
            while len(co) > 1 and co[0] == 0: co = co[1:]
            if len(co) < 2: continue
            rr = [z.real for z in np.roots(co) if abs(z.imag) < 1e-7 * max(1, abs(z))]
            if not rr: continue
            r = max(rr)
            if r > best + 1e-9: second = best; best = r; arg = v
            elif r > second: second = r
        res[size] = best; crit.setdefault(arg, []).append(size)
    pickle.dump(res, open(path.replace(".pkl", f"_scan{N}.pkl"), "wb"))
    print(f"scan n <= {N}: {len(res)} sizes; critical vertex values: {len(crit)}")
    for v, sz in sorted(crit.items(), key=lambda kv: -len(kv[1])):
        print(f"   {len(sz):5d} sizes, e.g. {sz[0]}: {sp.factor(sp.sympify(v, locals=loc))}")
