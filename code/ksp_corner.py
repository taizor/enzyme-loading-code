"""Find the realizable corners at which a candidate target's vertex value equals a given form Q (exact).
Usage: KS_PH=.. ksp_corner.py T "i;base(comma);k;f" "Q (n0..,W)" """
import sys, os, re, itertools, numpy as np, sympy as sp
T = int(sys.argv[1]); sys.argv = [sys.argv[0], str(T), "1", "1"] + sys.argv[2:]
import ksp_family as F, kshare_univ as U
spec = sys.argv[4].split(";"); i = int(spec[0]); base = tuple(spec[1].split(",")); k = int(spec[2]); f = int(spec[3])
mono = tuple(sorted([F.species(base[t], t) for t in range(T)] + [F.species("C1", k), F.species("FC", f)], key=str))
c = str(U.symbolic(F.Sx, mono, U.Rows(F.Sx)))
syms = sorted(set(re.findall(r"[a-zA-Z]\w*", c)) - {"W"}) + ["W"]; nS = len(syms) - 1
dd = F.parse_poly(c, syms)
NS = sp.symbols(f"n0:{T}"); WS = sp.Symbol("W"); loc = {f"n{t}": NS[t] for t in range(T)}; loc["W"] = WS
Q = sp.Poly(sp.sympify(sys.argv[5], locals=loc), *NS, WS); target = {tuple(m): int(v) for m, v in Q.terms()}
heads = {}
for kk, s_ in enumerate(syms[:-1]):
    head, j = s_.rsplit("_", 1); heads.setdefault(head, {})[int(j)] = kk
byt = {}
for h in heads: byt.setdefault(F.tier_of(h), []).append(h)
tiers = sorted(byt); opts = [F.tier_options(t, byt[t]) for t in tiers]
tier_sym = [F.tier_of(s_.rsplit("_", 1)[0]) for s_ in syms[:-1]]
found = 0
for ch in itertools.product(*opts):
    nz = [False] * nS
    for t, cht in zip(tiers, ch):
        for h, pt in zip(byt[t], cht):
            for j, kk in heads[h].items(): nz[kk] = bool(pt[j])
    val = {}
    for e, v in dd.items():
        if any(e[kk] > 0 and not nz[kk] for kk in range(nS)): continue
        agg = [0] * (T + 1)
        for kk in range(nS): agg[tier_sym[kk]] += e[kk]
        agg[T] = e[nS]; agg = tuple(agg); val[agg] = val.get(agg, 0) + v
    val = {a: v for a, v in val.items() if v}
    if val == target:
        found += 1
        if found <= 3: print("corner:", {h: cht_ for t, cht in zip(tiers, ch) for h, cht_ in zip(byt[t], cht)})
print("matching corners:", found)
