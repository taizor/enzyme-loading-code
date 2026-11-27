"""Check: the set of words of vertex letters (ksp_vletters.pkl), one letter per tier, equals the set of hull vertex values
of the universal formulas (kshare_vertex output <pkl>_V.pkl), compared at integer points.  Usage: ksp_vletters_check.py V.pkl T"""
import sys, pickle, itertools, random, numpy as np, sympy as sp
import ksp_tletters as TL
V = pickle.load(open(sys.argv[1], "rb")); T = int(sys.argv[2]); L = T - 1
LET = pickle.load(open("ksp_vletters.pkl", "rb"))
IDX = {s: i for i, s in enumerate(TL.STATES)}
W, n = sp.symbols("W n")
def mats(typ, nv, Wv):
    out = set(); res = []
    for Lt, prov in LET[typ]:
        M = np.zeros((20, 20), dtype=object)
        for (si, so), e in Lt.items(): M[IDX[si], IDX[so]] = int(e.subs({n: nv, W: Wv}))
        k = M.tobytes() if False else tuple(M.flatten())
        if k not in out: out.add(k); res.append(M)
    return res
random.seed(4)
for trial in range(2):
    ns = [random.randint(1, 4) for _ in range(T)]; Wv = random.randint(5, 30)
    NS = sp.symbols(f"n0:{T}")
    want = set()
    for s in V:
        e = sp.sympify(s.replace("^", "**"), locals={f"n{t}": NS[t] for t in range(T)} | {"W": W})
        x = int(e.subs({**dict(zip(NS, ns)), W: Wv}))
        if x: want.add(x)
    vecs = {tuple(np.eye(20, dtype=object)[IDX[TL.INIT]])}
    for t in range(L):
        typ = "first" if t == 0 else "mid"; Ms = mats(typ, ns[t], Wv); nxt = set()
        for v in vecs:
            va = np.array(v, dtype=object)
            for M in Ms:
                w = va.dot(M)
                if any(w): nxt.add(tuple(w))
        vecs = nxt
    finals = [M[:, IDX[TL.FINAL]] for M in mats("last", ns[L], Wv)]
    got = set()
    for v in vecs:
        va = np.array(v, dtype=object)
        for f in finals:
            x = int(va.dot(f))
            if x: got.add(x)
    print(f"n = {ns}, W = {Wv}: hull values {len(want)} distinct, words {len(got)} distinct; "
          f"words - hull {len(got - want)}, hull - words {len(want - got)}", flush=True)
