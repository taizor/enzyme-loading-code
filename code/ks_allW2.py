"""Exact numeric threshold for a kinase on every tier (no hull pruning): meet in the middle.  Left vectors
e_init M_0 ... M_{h-1}, right vectors M_h ... M_{T-1} e_final, both deduplicated after positive normalization;
min over pairs of the dot product, in chunks.  Bisection on W; then the critical pair's letter sequence is multiplied
symbolically.  Usage: ks_allW2.py n0,n1,... [...]"""
import sys, pickle, numpy as np, sympy as sp
from ks_allW import num_letters, IDX, LET, W, n
def mats(fl, Wv):
    res = []
    for f in fl:
        M = np.zeros((6, 6))
        for i, j, g in f: M[i, j] = g(Wv)
        res.append(M)
    return np.array(res)
def norm_dedup(V, seqs):
    s = np.abs(V).max(1); keep = s > 1e-14; V = V[keep] / s[keep, None]; seqs = [q for q, k in zip(seqs, keep) if k]
    _, idx = np.unique(np.round(V, 11), axis=0, return_index=True)
    return V[idx], [seqs[i] for i in idx]
def sides(ns, Wv, FL):
    T = len(ns); h = (T + 1) // 2
    v = np.zeros((1, 6)); v[0, IDX[(0, 1, 0, 1)]] = 1; sl = [()]
    for t in range(h):
        Ms = mats(FL[t], Wv); V = np.einsum("ai,mij->maj", v, Ms).reshape(-1, 6)
        S = [sl[a] + (m,) for m in range(len(Ms)) for a in range(len(sl))]
        v, sl = norm_dedup(V, S)
    r = np.zeros((1, 6)); r[0, IDX[(1, 1, 1, 1)]] = 1; sr = [()]
    for t in range(T - 1, h - 1, -1):
        Ms = mats(FL[t], Wv); R = np.einsum("mij,aj->mai", Ms, r).reshape(-1, 6)
        S = [(m,) + sr[a] for m in range(len(Ms)) for a in range(len(sr))]
        r, sr = norm_dedup(R, S)
    return v, sl, r, sr
def minpair(v, r, chunk=4000):
    best = (np.inf, None, None)
    for i in range(0, len(v), chunk):
        P = v[i:i + chunk] @ r.T; k = np.unravel_index(P.argmin(), P.shape)
        if P[k] < best[0]: best = (P[k], i + k[0], k[1])
    return best
def critical(ns):
    T = len(ns); typ = lambda t: "first" if t == 0 else ("last" if t == T - 1 else "mid")
    FL = [num_letters(typ(t), ns[t]) for t in range(T)]
    def neg(Wv):
        v, sl, r, sr = sides(ns, Wv, FL); return minpair(v, r)[0] < -1e-10
    lo, hi = 0.0, 1.0
    while neg(hi): lo, hi = hi, hi * 2
    for _ in range(36):
        mid = (lo + hi) / 2
        if neg(mid): lo = mid
        else: hi = mid
    v, sl, r, sr = sides(ns, hi * 0.9995, FL); _, i, j = minpair(v, r); seq = sl[i] + sr[j]
    nsym = sp.symbols(f"n0:{T}"); vec = {(0, 1, 0, 1): sp.Integer(1)}
    for t, li in enumerate(seq):
        nxt = {}
        for (si, so), e in LET[typ(t)][li].items():
            if si in vec: nxt[so] = nxt.get(so, 0) + vec[si] * e.subs(n, nsym[t])
        vec = nxt
    return hi, sp.factor(sp.expand(vec.get((1, 1, 1, 1), 0)))
if __name__ == "__main__":
    for arg in sys.argv[1:]:
        ns = [int(x) for x in arg.split(",")]; hi, val = critical(ns)
        print(f"ns = {ns}: W* ~ {hi:.5f}; critical value {val}", flush=True)
