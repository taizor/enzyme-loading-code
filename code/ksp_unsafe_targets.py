"""Unsafe side for given targets (no vertex-value file needed): for each (target spec, Q):
 (1) the target monomial (distinct variables) is a pattern of the formula set;
 (2) its universal formula has a realizable corner whose vertex value is exactly Q (exhaustive corner enumeration);
 (3) LP weights (kshare_unsafe.weights logic) separate it from every other pattern/identification, integer recheck.
Usage: KS_PH=.. ksp_unsafe_targets.py formulas.pkl jobs.txt   (lines: spec <TAB> Q)"""
import sys, re, itertools, pickle, numpy as np, sympy as sp
from scipy.optimize import linprog
path, jobs = sys.argv[1], sys.argv[2]
d = pickle.load(open(path, "rb")); T, m = d["T"], d["m"]; F = d["formulas"]; FD = {tuple(mo): c for mo, c in F}
sys.argv = [sys.argv[0], str(T), "1", "1"]
import ksp_family as FAM
NS = sp.symbols(f"n0:{T}"); WS = sp.Symbol("W"); loc = {f"n{t}": NS[t] for t in range(T)}; loc["W"] = WS
def weights(target):
    slots = sorted(set(target), key=str); tvec = np.r_[np.ones(len(slots)), 0]; rows = []
    for mono, _ in F:
        labs = sorted(set(mono), key=str); mult = {v: mono.count(v) for v in labs}
        opts = [[None] + [s for s in slots if (s[0] == "u" and v == s) or (s[0] != "u" and v[:-1] == s[:-1])] for v in labs]
        for ch in itertools.product(*opts):
            used = [s for s in ch if s is not None]
            if len(used) != len(set(used)): continue
            vec = np.zeros(len(slots) + 1)
            for v, s in zip(labs, ch):
                if s is None: vec[-1] += mult[v]
                else: vec[slots.index(s)] += mult[v]
            if not (None not in ch and sorted(used, key=str) == slots and all(mult[v] == 1 for v in labs)): rows.append(vec)
    R = np.unique(np.array(rows), axis=0)
    res = linprog(np.r_[np.zeros(len(slots)), -1.0], A_ub=-(tvec[None, :] - R), b_ub=-np.ones(len(R)),
                  bounds=[(-100, 100)] * len(slots) + [(-100, -1)], method="highs")
    if res.status != 0: return None, len(R)
    for sc in (1, 2, 4, 8):
        w = np.round(res.x * sc)
        if np.all((tvec - R) @ w >= 1): return dict(zip(slots, w[:-1])), w[-1], len(R)
    return None, len(R)
for line in open(jobs):
    spec, Qs = line.rstrip("\n").split("\t")
    i, base, k, f = spec.split(";"); base = tuple(base.split(",")); k = int(k); f = int(f)
    mono = tuple(sorted([FAM.species(base[t], t) for t in range(T)] + [FAM.species("C1", k), FAM.species("FC", f)], key=str))
    match = [mo for mo in FD if tuple(sorted(mo, key=str)) == mono]
    if not match: print(spec, "target NOT a pattern"); continue
    mo = match[0]; c = FD[mo]
    assert len(set(mo)) == len(mo)
    syms = sorted(set(re.findall(r"[a-zA-Z]\w*", c)) - {"W"}) + ["W"]; nS = len(syms) - 1
    dd = FAM.parse_poly(c, syms)
    Q = sp.Poly(sp.sympify(Qs, locals=loc), *NS, WS); target = {tuple(mm): int(v) for mm, v in Q.terms()}
    heads = {}
    for kk, s_ in enumerate(syms[:-1]):
        head, j = s_.rsplit("_", 1); heads.setdefault(head, {})[int(j)] = kk
    byt = {}
    for h in heads: byt.setdefault(FAM.tier_of(h), []).append(h)
    tiers = sorted(byt); opts = [FAM.tier_options(t, byt[t]) for t in tiers]
    tier_sym = [FAM.tier_of(s_.rsplit("_", 1)[0]) for s_ in syms[:-1]]
    corner = None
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
        if {a: v for a, v in val.items() if v} == target:
            corner = {h: p for t, cht in zip(tiers, ch) for h, p in zip(byt[t], cht)}; break
    print(f"{spec}: realizable corner with vertex value = Q: {corner is not None}", flush=True)
    if corner is None: continue
    print(f"   corner {corner}", flush=True)
    print(f"   weights {weights(mo)}", flush=True)
