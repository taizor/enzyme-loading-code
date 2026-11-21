"""Exhaustive check of the position certificate for ALL (n_up, n_down) in a range, via the 385 universal configurations.

For each configuration: G(W; hosts, S) is multi-affine in every segment sum S_j and every host triple.  With S_j = +-L_j
(extremes; L_j = 0 -> S_j = 0) and hosts at the 9 vertices, n_up = #up-hosts + sum_up L_j, n_down likewise.
Checks min over everything of G at W_c(n, m) = max(a, W_rr) (float, then exact for near-zero values) and records the
worst value just below W_c (tightness).  Usage: python3 univ_scan.py NMAX MMAX"""
import sys, pickle, itertools, time, numpy as np, sympy as sp
from motif_vertex2 import FWD, BWD
W = sp.Symbol("W")
V9 = np.array(sorted(set(FWD) | set(BWD)), float)

def prep(cfg):
    segs = [(sp.Symbol(s), m, ch) for s, m, ch in cfg["segs"]]
    hosts = [(tuple(sp.Symbol(v) for v in h), ch) for h, ch in cfg["hosts"]]
    loc = {str(s): s for s, _, _ in segs}; loc.update({str(v): v for h, _ in hosts for v in h}); loc["W"] = W
    G = sp.sympify(cfg["G"], locals=loc)
    Ss = [s for s, _, _ in segs]; hv = [v for h, _ in hosts for v in h]
    P = sp.Poly(G, *Ss, W)
    deg = P.degree(W)
    subsets = list(itertools.product((0, 1), repeat=len(Ss)))
    exprs = [[P.coeff_monomial(tuple(T) + (d,)) for d in range(deg + 1)] for T in subsets]
    nh = len(hosts)
    combos = np.array([[x for vtx in c for x in vtx] for c in itertools.product(V9, repeat=nh)], float) if nh else np.zeros((1, 0))
    C = np.zeros((len(combos), len(subsets), deg + 1))
    for ti, row in enumerate(exprs):
        for d, e in enumerate(row):
            f = sp.lambdify(hv, e, "numpy") if hv else (lambda e=e: float(e))
            C[:, ti, d] = np.broadcast_to(np.asarray(f(*combos.T) if hv else f(), float), (len(combos),))
    C = np.unique(C.reshape(len(combos), -1), axis=0).reshape(-1, len(subsets), deg + 1)
    hu = sum(1 for _, ch in hosts if ch == "u"); hd = nh - hu
    up = [j for j, (_, _, ch) in enumerate(segs) if ch == "u"]; dn = [j for j, (_, _, ch) in enumerate(segs) if ch == "d"]
    mins = [m for _, m, _ in segs]
    return dict(C=C, subsets=np.array(subsets), deg=deg, hu=hu, hd=hd, up=up, dn=dn, mins=mins, nseg=len(Ss))

def comps(total, idx, mins):
    if not idx:
        if total == 0: yield {}
        return
    j, rest = idx[0], idx[1:]
    for L in range(mins[j], total - sum(mins[k] for k in rest) + 1):
        for r in comps(total - L, rest, mins): yield {j: L, **r}

def Wc(n, m):
    a = m * (n + 2) - 1; b = (n - 1) * (m + 2); c = (2 * n - 1) * (m + 1)
    return max(a, (b + (b * b + 4 * c) ** 0.5) / 2)

def check(pr, n, m, Wv):
    C, subsets = pr["C"], pr["subsets"]; ns = pr["nseg"]
    cw = C @ (Wv ** np.arange(pr["deg"] + 1))          # (hv, subsets)
    worst = np.inf; arg = None
    for Lu in comps(n - pr["hu"], pr["up"], pr["mins"]) if n >= pr["hu"] else []:
        for Ld in comps(m - pr["hd"], pr["dn"], pr["mins"]) if m >= pr["hd"] else []:
            L = np.zeros(ns);
            for j, v in {**Lu, **Ld}.items(): L[j] = v
            sg = np.array(list(itertools.product((-1, 1), repeat=ns)), float) * L      # (signs, segs) = S values
            mon = np.prod(np.where(subsets[None, :, :] == 1, sg[:, None, :], 1.0), axis=2)   # (signs, subsets)
            vals = cw @ mon.T
            v = vals.min()
            if v < worst: worst = v; arg = (dict(Lu), dict(Ld))
    return worst, arg

if __name__ == "__main__":
    NMAX, MMAX = int(sys.argv[1]), int(sys.argv[2])
    cfgs = pickle.load(open("univ_configs.pkl", "rb")); t0 = time.time()
    prs = [prep(c) for c in cfgs]; print(f"prepared {len(prs)} configurations ({time.time()-t0:.0f}s)", flush=True)
    for n in range(1, NMAX + 1):
        for m in range(1, MMAX + 1):
            w = Wc(n, m); neg = 0; below = 0.0; crit = set()
            for ci, pr in enumerate(prs):
                v, _ = check(pr, n, m, w)
                if v < -1e-7 * max(1, w ** 3): neg += 1
                vb, _ = check(pr, n, m, w * (1 - 1e-6))
                if vb < -1e-12: crit.add(ci)
                below = min(below, vb)
            print(f"({n},{m}): W_c = {w:.6f} ({'a' if w == m*(n+2)-1 else 'W_rr'}); configs negative at W_c: {neg}; "
                  f"min just below: {below:+.2e}; critical configs: {sorted(crit)[:12]} ({time.time()-t0:.0f}s)", flush=True)
