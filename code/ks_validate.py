"""Numerical check of the KS universal formulas: det(L X Theta) at a random state (positions from random rates via
ks_pos2, concentrations random, free enzymes [E] = u_E + W * sum of E's complexes) equals the sum over all monomials of
coefficient(positions) * monomial, monomials enumerated over the actual species (labels = species).  Usage: ks_validate.py nu nd"""
import sys, itertools, pickle, numpy as np, symengine as se
from ks_pos import network, rates
from ks_pos2 import positions, theta
from famlaws import build_ext
import ks_univ as U
nu, nd = int(sys.argv[1]), int(sys.argv[2]); conv, A, B = network(nu, nd); crn, sp = build_ext(conv)
F = pickle.load(open("ks_univ.pkl", "rb")); At = A[-1]
rng = np.random.default_rng(11); f, b = rates(conv, nu, nd, rng)
a, y, cp = positions(conv, nu, nd, f, b); Th = theta(nu, nd, sp, a, y, cp)
Wv = 0.7
# species -> (type, position values)
info = {}
for i in range(nu + 1):
    if i < nu: info[f"A{i}"] = ("XA", {"a": a[i][0]})
for i in range(nu):
    info[f"K:A{i}"] = ("KA", {"p": cp[("K", "A", i)][0]}); info[f"F1:A{i+1}"] = ("FA", {"q": cp[("F1", "A", i + 1)][0] - 1})
for k in range(nd + 1): info[f"B{k}"] = ("XB", {"x": y[k][0], "xp": y[k][1]})
for k in range(nd):
    for E, T, key in (("K", "KB", "c"), (At, "AB", "r"), ("F2", "FB", "s")):
        kk = k if E != "F2" else k + 1; nm = f"{E}:B{kk}"; v = cp[("K" if E == "K" else ("At" if E == At else "F2"), "B", kk)]
        info[nm] = (T, {key: v[0], key + "p": v[1]})
conc = {s: np.exp(rng.normal()) for s in info}; u = {e: np.exp(rng.normal()) for e in ("K", "F1", "F2", "At")}
cpl = {"K": [s for s in info if s.startswith("K:")], "F1": [s for s in info if s.startswith("F1:")],
       "F2": [s for s in info if s.startswith("F2:")], "At": [s for s in info if s.startswith(At + ":")]}
x = {}
for s in sp:
    if s in info: x[s] = conc[s]
enzname = {"K": "K", "F1": "F1", "F2": "F2", "At": At}
for e, nm in enzname.items(): x[nm] = u[e] + Wv * sum(conc[c] for c in cpl[e])
L = np.zeros((5, len(sp)))
for j, s in enumerate(sp):
    parts = s.split(":")
    if "K" in parts: L[0, j] += 1
    if "F1" in parts: L[1, j] += 1
    if "F2" in parts: L[2, j] += 1
    L[3, j] += sum(1 for t in parts if t in A); L[4, j] += sum(1 for t in parts if t in B)
lhs = np.linalg.det(L @ np.diag([x[s] for s in sp]) @ Th)
# sum over monomials: assign each species of the network to a formula variable of its type (labels injective)
species_by_type = {}
for s, (T, _) in info.items(): species_by_type.setdefault(T, []).append(s)
tot = 0.0; kap = a[nu][0]
for m, c in F:
    ce = se.sympify(c)
    labs = sorted(set(v for v in m if v[0] != "u"), key=str); mult = {v: m.count(v) for v in labs}
    us = [v[1] for v in m if v[0] == "u"]
    pools = [species_by_type.get(v[0], []) for v in labs]
    for ch in itertools.product(*pools):
        if len(set(ch)) < len(ch): continue
        # labels of the same type are unordered: count each set once (labels ordered by species index)
        ok = True
        for i in range(len(labs)):
            for j in range(i + 1, len(labs)):
                if labs[i][0] == labs[j][0] and mult[labs[i]] == mult[labs[j]] and sp.index(ch[i]) > sp.index(ch[j]): ok = False
        if not ok: continue
        sub = {se.Symbol("W"): Wv, se.Symbol("k0"): kap}
        mon = np.prod([u[e] for e in us]) if us else 1.0
        for v, s in zip(labs, ch):
            T, pos = info[s]
            for key, val in pos.items(): sub[se.Symbol(f"{key}_{v[1]}")] = val
            mon *= conc[s] ** mult[v]
        tot += float(ce.subs(sub)) * mon
print(f"KS({nu},{nd}): det(L X Theta) = {lhs:.12g}, sum of universal formulas = {tot:.12g}, rel. diff {abs(lhs - tot) / abs(lhs):.1e}")
