"""Critical words: generator/vertex-letter words that are negative at W = W*(1 - eps) (W* = max form root), found through
the pruned left/right cones of ksp_safe_scan.py and evaluated exactly.  Prints each word's letters (multiset @ corners).
Usage: ksp_critical.py T nsizes [nmax] [seed] [1/eps]"""
import sys, random, numpy as np, sympy as sp, collections
T = int(sys.argv[1]); NS_ = int(sys.argv[2]); NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 3
SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 1; EPSD = int(sys.argv[5]) if len(sys.argv) > 5 else 10**5
sys.argv = ["x", str(T), "1"]
import ksp_safe_scan as S, ksp_tletters as TL
from ksp_rule import all_forms
L = T - 1; LET = S.LET
def desc(typ, k):
    vb, ch = LET[typ][k][1]
    return " ".join(f"{a}{b}" for a, b in vb) + "@" + "".join("".join(map(str, c)) for c in ch)
def run(ns):
    roots = []
    for b, d in all_forms([sp.Integer(x) for x in ns]):
        b, d = float(b), float(d); p, q = 2 - b, 1 - 2 * b + d; roots.append((-p + (p * p - 4 * q) ** 0.5) / 2)
    imax = max(range(len(roots)), key=lambda i: roots[i])
    Wq = sp.Rational(roots[imax]).limit_denominator(10**9) * (1 - sp.Rational(1, EPSD)); Wv = float(Wq); h = (L + 1) // 2
    v0 = np.zeros(20); v0[S.IDX[TL.INIT]] = 1; Sv = np.array([v0]); provS = [()]
    for t in range(h):
        Ms, li = S.mats("first" if t == 0 else "mid", ns[t], Wv)
        C = np.vstack([Sv @ M for M in Ms]); prov = [p + (li[m],) for m in range(len(Ms)) for p in provS]
        Sv, keep = S.prune(C); provS = [prov[k] for k in keep]
    Ms, li = S.mats("last", ns[L], Wv, reduce=False)
    R, keep = S.prune(np.array([M[:, S.IDX[TL.FINAL]] for M in Ms])); provR = [(li[k],) for k in keep]
    for t in range(L - 1, h - 1, -1):
        Ms, li = S.mats("mid", ns[t], Wv)
        C = np.vstack([(M @ R.T).T for M in Ms]); prov = [(li[m],) + p for m in range(len(Ms)) for p in provR]
        R, keep = S.prune(C); provR = [prov[k] for k in keep]
    vals = Sv @ R.T; cand = np.argwhere(vals < 0)
    words = set()
    for a, b in cand:
        w = provS[a] + provR[b]
        v = {S.IDX[TL.INIT]: sp.Integer(1)}
        for t, k in enumerate(w):
            typ = "first" if t == 0 else ("last" if t == L else "mid"); nx = {}
            for i, j, x in S.exact_letter(typ, k, ns[t], Wq):
                if i in v: nx[j] = nx.get(j, 0) + v[i] * x
            v = nx
        if v.get(S.IDX[TL.FINAL], 0) < 0: words.add(w)
    return imax, roots[imax], words
if __name__ == "__main__":
    random.seed(SEED); fam = collections.Counter()
    for _ in range(NS_):
        ns = [random.randint(1, NMAX) for _ in range(T)]
        imax, W, words = run(ns)
        print(f"n = {ns}: max form {imax} (W* = {W:.4f}), exact negative words at W*(1-eps): {len(words)}", flush=True)
        for w in sorted(words):
            s = " | ".join(desc("first" if t == 0 else ("last" if t == L else "mid"), k) for t, k in enumerate(w))
            print("    ", s, flush=True)
