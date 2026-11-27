"""Tight chains whose middle tiers are ALL KX (the base family of the X/PX split): all 2^(T-2) sign sequences, all 28 left
and 13 right boundary vectors.  Test (exact, flint): g(K_w + t) has nonnegative coefficients in (m, t) for a word w; else
(even T) g = q Q_T + r with q(K_rev + t), r(K_rev + t) nonnegative (then g >= 0 for W >= R_T).  Reports separately the
X/PX-start left vectors [1, -+n0, 0, 0], [1, 1 -+ n0, 1, W + 1 -+ n0] (which must be settled by WORDS alone).
Usage: kx_only_check.py T"""
import sys, pickle, itertools, sympy as sp, flint
from casc_grammar2 import words, ev
T = int(sys.argv[1]); L = T - 2
LV, RV = pickle.load(open("tight_T4_bnd.pkl", "rb"))
names = tuple(f"m{i}" for i in range(T)) + ("W",)
ctx = flint.fmpz_mpoly_ctx.get(names, "lex"); G = ctx.gens(); Wf = G[T]
def fl(e, last):
    s = str(sp.expand(e)).replace("^", "**")
    return eval(s, {}, {"n0": 1 + G[0], "n3": 1 + G[last], "W": Wf}) + 0 * Wf
LVf = [[fl(x, T - 1) for x in v] for v in LV]; RVf = [[fl(x, T - 1) for x in v] for v in RV]
n0s = sp.Symbol("n0")
START = {i for i, v in enumerate(LV) if [sp.expand(x) for x in v] in ([1, -n0s, 0, 0], [1, n0s, 0, 0], [1, 1 - n0s, 1, sp.Symbol("W") - n0s + 1], [1, n0s + 1, 1, sp.Symbol("W") + n0s + 1])}
def KX(s, t):
    n = 1 + G[t]; xi = s * n; Z = 0 * Wf
    return [[1 + Z, -xi, Z, Z], [Z, -(xi + 1), Z, Z], [Z, Z, Z - 1, xi], [Z, Z, Z, Wf + xi + 1]]
ctxt = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)) + ("t",), "lex"); GT = ctxt.gens(); tt = GT[T]
NT = {f"n{i}": 1 + GT[i] for i in range(T)}
nS = sp.symbols(f"n0:{T}")
WS = words(T); KS = [eval(str(sp.expand(ev(w, list(nS)))).replace("^", "**"), {}, dict(NT)) + 0 * tt for w in WS]
Krev = eval(str(sp.expand(ev(("d", "m") + ("g", "m") * ((T - 2) // 2), list(nS)))).replace("^", "**"), {}, dict(NT)) + 0 * tt if T % 2 == 0 else None
POW = {}
def at(g, K, key):
    byd = {}
    for e, c in g.to_dict().items(): byd.setdefault(e[T], {})[tuple(e[:T]) + (0,)] = c
    pw = POW.setdefault(key, [1 + 0 * tt])
    while len(pw) <= max(byd, default=0): pw.append(pw[-1] * (K + tt))
    out = 0 * tt
    for d, v in byd.items(): out += ctxt.from_dict(v) * pw[d]
    return out
nonneg = lambda p: all(c >= 0 for c in p.coeffs())
if T % 2 == 0:   # Q_T in (m, W)
    sub = lambda e: eval(str(sp.expand(e)).replace("^", "**"), {}, {**{f"n{i}": 1 + G[i] for i in range(T)}, "W": Wf}) + 0 * Wf
    pr = 1
    for k in range(1, T): pr *= nS[k] + 1
    QT = sub((sp.Symbol("W") - ev(("d", "m") + ("g", "m") * ((T - 2) // 2), list(nS))) * (sp.Symbol("W") - nS[0] + 1) - nS[0] ** 2 * pr)
def wdeg(g): return max((e[T] for e in g.to_dict()), default=0)
def divQ(g):   # g = q QT + r, r of W-degree <= 1 (QT monic in W of degree 2)
    q = 0 * Wf; r = g
    while wdeg(r) >= 2:
        d = wdeg(r); lead = ctx.from_dict({e[:T] + (0,): c for e, c in r.to_dict().items() if e[T] == d})
        term = lead * Wf ** (d - 2); q += term; r = r - term * QT
    return q, r
ORDER = list(range(len(KS)))
stat = {"start": [0, 0], "other": [0, 0, 0]}; seen = set(); used = {}
for li, l in enumerate(LVf):
    for sg in itertools.product((1, -1), repeat=L):
        v = l
        for t, s in enumerate(sg):
            M = KX(s, t + 1); v = [sum((v[i] * M[i][j] for i in range(4)), 0 * Wf) for j in range(4)]
        for r in RVf:
            g = sum((a * b for a, b in zip(v, r)), 0 * Wf)
            if g == 0: continue
            key = (li in START, str(g))
            if key in seen: continue
            seen.add(key)
            ok = None
            for pos, j in enumerate(ORDER):
                if nonneg(at(g, KS[j], j)): ok = j; ORDER.insert(0, ORDER.pop(pos)); break
            cls = "start" if li in START else "other"
            if ok is not None:
                stat[cls][0] += 1; used[WS[ok]] = used.get(WS[ok], 0) + 1; continue
            if cls == "other" and T % 2 == 0:
                q, rr = divQ(g)
                if nonneg(at(q, Krev, 'r')) and nonneg(at(rr, Krev, 'r')): stat[cls][1] += 1; continue
            stat[cls][-1] += 1; print("  OPEN", li, sg, str(g)[:200], flush=True)
print(f"T = {T}: X/PX-start: {stat['start'][0]} by a word, {stat['start'][1]} open;  other left vectors: {stat['other'][0]} by a word, "
      f"{stat['other'][1]} by Q_T, {stat['other'][2]} open")
print("   words used:", sorted(((" ".join(w), c) for w, c in used.items()), key=lambda x: -x[1])[:8])
