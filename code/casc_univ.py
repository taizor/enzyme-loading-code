"""Universal coefficient formulas for a general cascade (casc_pos.py conventions), all enzymes at loading <= 1/W.
Types per tier t: X (free, position x), KX (kinase complex, p), PX (phosphatase complex, q); free parts u_E for every
enzyme (E1, each phosphatase, each internal kinase K_t = top of tier t-1, whose position is kappa_{t-1}).
The free top form of the last tier is an ordinary X.  Coefficient of a monomial = coefficient in the det restricted to its
species and the enzymes.  Usage: python3 casc_univ.py T phos(e.g. P,P,P) out.pkl"""
import sys, pickle, itertools, time, sympy as sp
from multiprocessing import Pool
W = sp.Symbol("W")
LET = "ABCDEFGH"

def setup(T, phos):
    P = sorted(set(phos)); D = 1 + len(P) + T
    e = lambda k: sp.Matrix([[1 if j == k else 0 for j in range(D)]])
    lawE1 = 0; lawP = {p: 1 + j for j, p in enumerate(P)}; lawF = [1 + len(P) + t for t in range(T)]
    z = {"E1": e(0)}
    for p in P: z[p] = e(0) - e(lawP[p])
    kap = [sp.Symbol(f"k{t}") for t in range(T - 1)]
    zK = [z["E1"]]; dl = []
    for t in range(T):
        dl.append(zK[t] - z[phos[t]])
        if t < T - 1: zK.append(-zK[t] + kap[t] * dl[t] + e(lawF[t]))
    types = []
    for t in range(T): types += [("X", t), ("KX", t), ("PX", t)]
    enz = ["E1"] + P + [f"K{t}" for t in range(1, T)]
    return dict(T=T, phos=phos, P=P, D=D, e=e, lawP=lawP, lawF=lawF, z=z, zK=zK, dl=dl, kap=kap, types=types, enz=enz)

def lawvec(S, kind, t=None, name=None):
    v = [0] * S["D"]
    if kind == "X": v[S["lawF"][t]] += 1
    elif kind == "KX":
        v[S["lawF"][t]] += 1
        if t == 0: v[0] += 1
        else: v[S["lawF"][t - 1]] += 1
    elif kind == "PX": v[S["lawF"][t]] += 1; v[S["lawP"][S["phos"][t]]] += 1
    elif kind == "enz":
        if name == "E1": v[0] += 1
        elif name in S["lawP"]: v[S["lawP"][name]] += 1
        else: v[S["lawF"][int(name[1:]) - 1]] += 1
    return sp.Matrix([v]).T

def rowvec(S, kind, t, x=None, name=None):
    if kind == "X": return -S["zK"][t] + x * S["dl"][t] + S["e"](S["lawF"][t])
    if kind in ("KX", "PX"): return x * S["dl"][t] + S["e"](S["lawF"][t])
    if name == "E1" or name in S["lawP"]: return S["z"][name]
    return S["zK"][int(name[1:])]

def enzyme_of(S, kind, t):
    if kind == "KX": return "E1" if t == 0 else f"K{t}"
    if kind == "PX": return S["phos"][t]
    return None

def coefficient(S, mono):
    """mono: tuple of variables: ('u', enzname) or (kind, t, label)."""
    vs = sorted(set(mono), key=str); val = {}; row = {}; law = {}
    for v in vs:
        if v[0] != "u":
            kind, t, lab = v; x = sp.Symbol(f"{ {'X': 'x', 'KX': 'p', 'PX': 'q'}[kind] }{t}_{lab}")
            val[v] = sp.Symbol(f"c_{kind}{t}_{lab}"); row[v] = rowvec(S, kind, t, x); law[v] = lawvec(S, kind, t)
    for E in S["enz"]:
        val[("E", E)] = sp.Symbol(f"u_{E}") + W * sum((val[v] for v in vs if v[0] != "u" and enzyme_of(S, v[0], v[1]) == E), sp.Integer(0))
        row[("E", E)] = rowvec(S, "enz", None, name=E); law[("E", E)] = lawvec(S, "enz", name=E)
    M = sp.zeros(S["D"], S["D"])
    for k in val: M += val[k] * law[k] * row[k]
    Pd = sp.expand(M.det(method="berkowitz"))
    gens = [val[v] for v in vs if v[0] != "u"] + [sp.Symbol(f"u_{E}") for E in S["enz"]]
    target = sp.Integer(1)
    for v in mono: target *= (sp.Symbol(f"u_{v[1]}") if v[0] == "u" else val[v])
    if Pd == 0: return sp.Integer(0)
    poly = sp.Poly(Pd, *gens); mon = sp.Poly(target, *gens).monoms()[0]
    return sp.factor(poly.coeff_monomial(mon))

def partitions(k, maxpart):
    if k == 0: yield (); return
    def rec(k, mx):
        if k == 0: yield (); return
        for p in range(min(k, mx), 0, -1):
            for r in rec(k - p, p): yield (p,) + r
    yield from rec(k, maxpart)

def patterns(S):
    U = [("u", E) for E in S["enz"]]
    alltypes = [("u", E) for E in S["enz"]] + list(S["types"])
    for combo in itertools.combinations_with_replacement(range(len(alltypes)), S["D"]):
        cnt = {}
        for i in combo: cnt[i] = cnt.get(i, 0) + 1
        per = []
        for i, k in cnt.items():
            ty = alltypes[i]
            mx = 1 if ty[0] in ("u", "X") else 2
            per.append([(ty, part) for part in partitions(k, mx)])
        for choice in itertools.product(*per):
            mono = []
            for ty, part in choice:
                if ty[0] == "u": mono += [ty] * part[0]
                else:
                    for lab, mult in enumerate(part, 1): mono += [(ty[0], ty[1], lab)] * mult
            yield tuple(mono)

def law_feasible(S, mono):
    """Cauchy-Binet: some choice of DISTINCT columns (each complex -> itself or its enzyme, u -> its enzyme) must have
    linearly independent law vectors; otherwise the coefficient is identically 0."""
    import numpy as np
    opts = []
    for v in mono:
        if v[0] == "u": opts.append([("E", v[1])])
        else:
            o = [v]; E = enzyme_of(S, v[0], v[1])
            if E: o.append(("E", E))
            opts.append(o)
    def vec(c):
        if c[0] == "E": return np.array(lawvec(S, "enz", name=c[1]), float).ravel()
        return np.array(lawvec(S, c[0], c[1]), float).ravel()
    for ch in itertools.product(*opts):
        if len(set(ch)) < len(ch): continue
        if abs(np.linalg.det(np.array([vec(c) for c in ch]))) > 0.5: return True
    return False

_S = None
def _init(T, phos):
    global _S; _S = setup(T, phos)
def _work(mono):
    return mono, str(coefficient(_S, mono))

if __name__ == "__main__":
    T = int(sys.argv[1]); phos = sys.argv[2].split(","); out = sys.argv[3]
    S = setup(T, phos); allp = list(patterns(S)); t0 = time.time()
    pats = [p for p in allp if len(p) == S['D'] and law_feasible(S, p)]
    print(f"law-rank filter: {len(allp)} -> {len(pats)} patterns ({time.time()-t0:.0f}s)", flush=True)
    print(f"T = {T}, phos = {phos}: {len(pats)} patterns", flush=True)
    res = []
    with Pool(2, initializer=_init, initargs=(T, phos)) as pool:
        for i, (mono, c) in enumerate(pool.imap_unordered(_work, pats, chunksize=50)):
            if c != "0": res.append((mono, c))
            if i % 2000 == 0: print(i, len(res), f"{time.time()-t0:.0f}s", flush=True)
    print(f"nonzero universal formulas: {len(res)} ({time.time()-t0:.0f}s)")
    pickle.dump(dict(T=T, phos=phos, formulas=res), open(out, "wb"))
