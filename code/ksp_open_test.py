"""Do the open-ended problems of Lemma 71 have the threshold of the CLOSED path of the same length?
PREFIX(m): tiers 0..m-1 (first, middle...), final-state coordinate after a middle tier.  SUFFIX(m): level-0 start, middle
tiers, last tier.  Test at W*(1 + eps) (all retained words >= 0, exact) and W*(1 - eps) (some negative), W* = max root of
the closed m-tier forms (Theorem 38 for m = 2, Conjecture 64 for m >= 3).  Usage: ksp_open_test.py m nsizes [nmax] [seed] [1/eps]"""
import sys, random, numpy as np, sympy as sp, time
m = int(sys.argv[1]); NSZ = int(sys.argv[2]); NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 3
SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 1; EPSD = int(sys.argv[5]) if len(sys.argv) > 5 else 10**6
sys.argv = ["x", "4", "1"]
import ksp_safe_scan as S, ksp_tletters as TL
from ksp_rule import all_forms
FIN = S.IDX[TL.FINAL]; Z = S.IDX[(0, 0, 0, 0, 0, 0)]
def wstar(ns):
    if len(ns) == 2:
        n0, n1 = ns; a = n1 * (n0 + 2) - 1; b = n0 * (n1 + 2) - 2; c = 2 * n0 * (n1 + 1) - 1
        return max(a, (b + (b * b + 4 * c) ** 0.5) / 2)
    r = []
    for b, d in all_forms([sp.Integer(x) for x in ns]):
        b, d = float(b), float(d); p, q = 2 - b, 1 - 2 * b + d; r.append((-p + (p * p - 4 * q) ** 0.5) / 2)
    return max(r)
def minval(ns, Wq, kind):
    Wv = float(Wq); v0 = np.zeros(20); v0[S.IDX[TL.INIT] if kind == "prefix" else Z] = 1
    V = np.array([v0]); prov = [()]
    for t in range(m):
        typ = ("first" if t == 0 else "mid") if kind == "prefix" else ("last" if t == m - 1 else "mid")
        Ms, li = S.mats(typ, ns[t], Wv, reduce=(typ != "last"))
        C = np.vstack([V @ M for M in Ms]); P = [p + (li[k],) for k in range(len(Ms)) for p in prov]
        V, keep = S.prune(C); prov = [P[k] for k in keep]
    mn = None
    for p in prov:
        v = {S.IDX[TL.INIT] if kind == "prefix" else Z: sp.Integer(1)}
        for t, k in enumerate(p):
            typ = ("first" if t == 0 else "mid") if kind == "prefix" else ("last" if t == m - 1 else "mid"); w = {}
            for i, j, x in S.exact_letter(typ, k, ns[t], Wq):
                if i in v: w[j] = w.get(j, 0) + v[i] * x
            v = w
        x = v.get(FIN, 0)
        if x != 0 and (mn is None or x < mn): mn = x
    return mn
random.seed(SEED)
for _ in range(NSZ):
    ns = [random.randint(1, NMAX) for _ in range(m)]; W0 = sp.Rational(wstar(ns)).limit_denominator(10**9); t0 = time.time()
    res = []
    for kind in ("prefix", "suffix"):
        hi = minval(ns, W0 * (1 + sp.Rational(1, EPSD)), kind); lo = minval(ns, W0 * (1 - sp.Rational(1, EPSD)), kind)
        res.append(f"{kind}: hi {sp.sign(hi)}, lo {sp.sign(lo)}")
    print(f"m = {m}, n = {ns}, closed W* = {float(W0):.5f}: {'; '.join(res)} ({time.time()-t0:.0f}s)", flush=True)
