"""Symbolic-in-size proof, stage 1: for every configuration, every host vertex combination and every sign vector,
substitute  L_j = minL_j + l_j (l_j >= 0),  S_j = sigma_j L_j,  n = #up-hosts + sum_up L_j,  m = #dn-hosts + sum_dn L_j,
W = a(n, m) + t (t >= 0),  a = m(n + 2) - 1,  and test whether ALL coefficients of the resulting polynomial in (t, l_j)
are >= 0.  If so, the coefficient is >= 0 for every size and every W >= a (hence at W_c = max(a, W_rr) >= a).
Coefficients are evaluated exactly (integers: hosts and sigma are integers at vertices).
Failing cases are written to univ_fail.pkl for stage 2."""
import sys, pickle, itertools, time, numpy as np, sympy as sp
from motif_vertex2 import FWD, BWD
W, t = sp.symbols("W t")
V9 = sorted(set(FWD) | set(BWD))

def variants(cfg):
    """n_up >= 1 and n_down >= 1: if a chain has no hosts and its minimum lengths sum to 0, split into cases
    'segment j of that chain has L_j >= 1' (these cases cover every admissible size)."""
    segs = cfg["segs"]; hosts = cfg["hosts"]; out = [list(segs)]
    for ch in ("u", "d"):
        if sum(1 for _, c in hosts if c == ch) == 0 and sum(m for _, m, c in segs if c == ch) == 0:
            idx = [j for j, (_, _, c) in enumerate(segs) if c == ch]
            out = [[(s, m + (1 if j == k else 0), c) for j, (s, m, c) in enumerate(v)] for v in out for k in idx]
    return out

def stage1(cfg, ci):
    res = []; tot = 0
    for segsv in variants(cfg):
        f, nt = stage1v(cfg, ci, segsv); res += f; tot += nt
    return res, tot

def stage1v(cfg, ci, segsv):
    segs = [(sp.Symbol(s), m, ch) for s, m, ch in segsv]
    hosts = [(tuple(sp.Symbol(v) for v in h), ch) for h, ch in cfg["hosts"]]
    loc = {str(s): s for s, _, _ in segs}; loc.update({str(v): v for h, _ in hosts for v in h}); loc["W"] = W
    G = sp.sympify(cfg["G"], locals=loc)
    ls = [sp.Symbol(f"l{j}") for j in range(len(segs))]; sg = [sp.Symbol(f"sg{j}") for j in range(len(segs))]
    L = [m + l for (_, m, _), l in zip(segs, ls)]
    hu = sum(1 for _, ch in hosts if ch == "u"); hd = len(hosts) - hu
    n = hu + sum(Lj for Lj, (_, _, ch) in zip(L, segs) if ch == "u"); m = hd + sum(Lj for Lj, (_, _, ch) in zip(L, segs) if ch == "d")
    a = m * (n + 2) - 1
    sub = {W: a + t}; sub.update({s: g * Lj for (s, _, _), g, Lj in zip(segs, sg, L)})
    Gs = sp.expand(G.subs(sub, simultaneous=True))
    # reduce sigma^2 = 1
    Gs = sp.expand(Gs.replace(lambda e: e.is_Pow and e.base in sg and e.exp.is_integer, lambda e: e.base ** (int(e.exp) % 2)))
    P = sp.Poly(Gs, t, *ls)
    hv = [v for h, _ in hosts for v in h]
    combos = list(itertools.product(V9, repeat=len(hosts)))
    signs = list(itertools.product((-1, 1), repeat=len(segs)))
    Hx = np.array([[x for vtx in c for x in vtx] for c in combos], dtype=np.int64).reshape(len(combos), -1)
    Sx = np.array(signs, dtype=np.int64).reshape(len(signs), -1)
    # grid: all (host combo, sign) pairs
    Hg = np.repeat(Hx, len(signs), axis=0); Sg = np.tile(Sx, (len(combos), 1))
    args = list(Hg.T) + list(Sg.T)
    fail = np.zeros(len(Hg), bool); vals = []
    terms = P.terms()
    for mon, c in terms:
        f = sp.lambdify(hv + sg, c, "numpy")
        v = np.broadcast_to(np.asarray(f(*args)), (len(Hg),)).astype(np.int64)
        fail |= v < 0; vals.append(v)
    idx = np.nonzero(fail)[0]
    gens = tuple(str(x) for x in (t, *ls)); nstr = str(sp.expand(n)); mstr = str(sp.expand(m))
    out = []
    for i in idx:
        poly = tuple((mon, int(v[i])) for (mon, _), v in zip(terms, vals) if v[i] != 0)
        out.append((ci, tuple(mm for _, mm, _ in segsv), combos[i // len(signs)], signs[i % len(signs)], (gens, poly, nstr, mstr)))
    return out, len(Hg)

if __name__ == "__main__":
    cfgs = pickle.load(open("univ_configs.pkl", "rb")); t0 = time.time()
    fails = []; tot = 0; bycfg = {}
    for ci, cfg in enumerate(cfgs):
        f, nt = stage1(cfg, ci); tot += nt; fails += f
        if f: bycfg[ci] = len(f)
    print(f"stage 1: {tot} (config, host vertex, sign) cases; failing coefficient-positivity at W = a + t: {len(fails)} "
          f"in {len(bycfg)} configurations ({time.time()-t0:.0f}s)")
    print("failing configs:", bycfg)
    pickle.dump(fails, open("univ_fail.pkl", "wb"))
    polys = {}
    for ci, mins, hvx, sgn, key in fails: polys.setdefault(key, []).append((ci, mins, hvx, sgn))
    print("distinct failing polynomials:", len(polys))
    pickle.dump(polys, open("univ_fail_polys.pkl", "wb"))
