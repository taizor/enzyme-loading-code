"""Numeric safe-side scan of Conjecture 64 through vertex-letter words (ksp_vletters.pkl): at given sizes and W, is every
hull vertex value (every word of letters, one per tier) >= 0?  Left vectors are propagated tier by tier and pruned to the
extreme rays of their cone (LP redundancy test; a value is >= 0 on the cone iff it is >= 0 on its extreme rays).
At W_hi = W* (1 + eps) all words should be >= 0, at W_lo = W* (1 - eps) some word < 0  (W* = largest root over all_forms).
Usage: ksp_safe_scan.py T nsizes [nmax] [seed] [1/eps]"""
import sys, os, pickle, random, time, numpy as np, sympy as sp
from scipy.optimize import linprog
import ksp_tletters as TL
from ksp_rule import all_forms
T = int(sys.argv[1]); NSZ = int(sys.argv[2]); NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 4
SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 1; L = T - 1
EPSD = int(sys.argv[5]) if len(sys.argv) > 5 else 10**6     # eps = 1/EPSD
LET = pickle.load(open("ksp_vletters.pkl", "rb")); IDX = {s: i for i, s in enumerate(TL.STATES)}
W, n = sp.symbols("W n")
FUN = {typ: [(None, [(IDX[si], IDX[so], sp.lambdify((n, W), e, "math")) for (si, so), e in Lt.items()])
             for Lt, _ in LET[typ]] for typ in LET}
def mats(typ, nv, Wv, reduce=True):
    """float letters at (n, W) and their original indices; reduce: keep a generating subset of the letter cone"""
    out = []
    for _, ents in FUN[typ]:
        M = np.zeros((20, 20))
        for i, j, f in ents: M[i, j] = f(nv, Wv)
        out.append(M)
    idx = list(range(len(out)))
    if reduce:
        _, keep = prune(np.array([M.flatten() for M in out]))
        idx = [idx[k] for k in keep]
    return [out[k] for k in idx], idx
def prune_once(V, tol):
    keep = np.ones(len(V), bool)
    for k in np.argsort(-np.abs(V).sum(axis=1)):
        others = np.where(keep)[0]; others = others[others != k]
        if len(others) == 0: continue
        A = V[others].T
        res = linprog(np.zeros(len(others)), A_eq=A, b_eq=V[k], bounds=(0, None), method="highs")
        if res.status == 0 and np.abs(A @ res.x - V[k]).max() < tol: keep[k] = False
    return np.where(keep)[0]
def prune(V, tol=1e-9, chunk=1500):
    """indices of a generating subset of cone(rows of V): normalization, dedup, chunked LP redundancy elimination"""
    ids = np.where(np.linalg.norm(V, axis=1) > 1e-12)[0]
    nz = np.where(np.abs(V).max(axis=0) > 0)[0]
    X = V[ids][:, nz]
    if not os.environ.get('NOEQUIL'):          # column equilibration (cone membership is invariant under column scaling)
        X = X / np.abs(X).max(axis=0)[None, :]
    X = X / np.linalg.norm(X, axis=1)[:, None]
    _, first = np.unique(np.round(X, 10), axis=0, return_index=True); ids = ids[first]; X = X[first]
    while len(ids) > chunk:
        perm = np.random.default_rng(0).permutation(len(ids)); kept = []
        for i in range(0, len(ids), chunk):
            sub = perm[i:i + chunk]; kept.extend(sub[prune_once(X[sub], tol)])
        kept = np.array(sorted(kept)); shrink = len(kept) < 0.9 * len(ids)
        ids, X = ids[kept], X[kept]
        if not shrink: break
    k = prune_once(X, tol)
    Vn = V[ids[k]]; return Vn / np.linalg.norm(Vn, axis=1)[:, None], ids[k]
EXACT = {typ: [[(IDX[si], IDX[so], sp.lambdify((n, W), e, "sympy")) for (si, so), e in Lt.items()] for Lt, _ in LET[typ]]
         for typ in LET}
def exact_letter(typ, k, nv, Wq):
    return [(i, j, sp.Rational(f(sp.Integer(nv), Wq))) for i, j, f in EXACT[typ][k]]
def min_value(ns, Wv, Wq):
    """float pruning with provenance; the retained left/right words are then evaluated EXACTLY at W = Wq (rational)"""
    h = (L + 1) // 2
    v0 = np.zeros(20); v0[IDX[TL.INIT]] = 1; S = np.array([v0]); provS = [()]
    for t in range(h):
        Ms, li = mats("first" if t == 0 else "mid", ns[t], Wv)
        C = np.vstack([S @ M for M in Ms]); prov = [p + (li[m],) for m in range(len(Ms)) for p in provS]
        S, keep = prune(C); provS = [prov[k] for k in keep]
    Ms, li = mats("last", ns[L], Wv, reduce=False)
    S2, keep = prune(np.array([M[:, IDX[TL.FINAL]] for M in Ms])); R = S2; provR = [(li[k],) for k in keep]
    for t in range(L - 1, h - 1, -1):
        Ms, li = mats("mid", ns[t], Wv)
        C = np.vstack([(M @ R.T).T for M in Ms]); prov = [(li[m],) + p for m in range(len(Ms)) for p in provR]
        R, keep = prune(C); provR = [prov[k] for k in keep]
    # exact evaluation of the retained words
    cache = {}
    def let(typ, k, t):
        key = (typ, k, t)
        if key not in cache: cache[key] = exact_letter(typ, k, ns[t], Wq)
        return cache[key]
    lefts = []
    for p in provS:
        v = {IDX[TL.INIT]: sp.Integer(1)}
        for t, k in enumerate(p):
            w = {}
            for i, j, x in let("first" if t == 0 else "mid", k, t):
                if i in v: w[j] = w.get(j, 0) + v[i] * x
            v = w
        lefts.append(v)
    rights = []
    for p in provR:
        r = {IDX[TL.FINAL]: sp.Integer(1)}
        for t, k in reversed(list(zip(range(h, L + 1), p))):
            w = {}
            for i, j, x in let("last" if t == L else "mid", k, t):
                if j in r: w[i] = w.get(i, 0) + x * r[j]
            r = w
        rights.append(r)
    mn = None; arg = None
    for a, v in enumerate(lefts):
        for b, r in enumerate(rights):
            x = sum(v[i] * r[i] for i in v if i in r)
            if mn is None or x < mn: mn, arg = x, (provS[a], provR[b])
    return mn, (len(S), len(R)), arg
if __name__ == "__main__":
    random.seed(SEED); NS = sp.symbols(f"n0:{T}")
    for k in range(NSZ):
        ns = [random.randint(1, NMAX) for _ in range(T)]
        if os.environ.get('N0ZERO'): ns[0] = 0
        roots = []
        for b, d in all_forms([sp.Integer(x) for x in ns]):
            b, d = float(b), float(d)        # (W+1)^2 - b(W+2) + d = W^2 + (2-b)W + (1-2b+d)
            p, q = 2 - b, 1 - 2 * b + d; roots.append((-p + (p * p - 4 * q) ** 0.5) / 2)
        Ws = max(roots); t0 = time.time()
        W0 = sp.Rational(Ws).limit_denominator(10**9); Whi = W0 * (1 + sp.Rational(1, EPSD)); Wlo = W0 * (1 - sp.Rational(1, EPSD))
        hi, nhi, _ = min_value(ns, float(Whi), Whi); lo, nlo, arg = min_value(ns, float(Wlo), Wlo)
        ok = hi >= 0 and lo < 0
        print(f"n = {ns}: W* = {Ws:.6f} (form {roots.index(Ws)}), exact min of retained words at W*(1+eps): sign {sp.sign(hi)}, "
              f"at W*(1-eps): sign {sp.sign(lo)} (word {arg}); cone sizes {nhi}/{nlo}, {'OK' if ok else 'CHECK'} ({time.time()-t0:.0f}s)", flush=True)
