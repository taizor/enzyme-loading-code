"""Checks for kshare universal formulas (pickle from kshare_univ.py):
 (1) sum over all monomials of the actual network (sizes ns) = det(L X Theta) at a random state (kshare kernel);
 (2) stable-sign orientation: sign(det L X Theta) * stable sign of the true Jacobian (50 digits) on random states, and the
     sign of the reference coefficient (all free enzyme parts x free form of the last tier);
 (3) translation invariance per tier (shift every coordinate j of tier t, kappa included) and degree <= 1 in every symbol.
Usage: kshare_check.py formulas.pkl ns(e.g. 1,2,1)"""
import sys, itertools, pickle, numpy as np, mpmath as mp, symengine as se, sympy as sp
from famlaws import build_ext
import kshare as KS
from kshare_univ import setup, symbolic, Rows
d = pickle.load(open(sys.argv[1], "rb")); T, S = d["T"], set(d["S"]); ns = [int(x) for x in sys.argv[2].split(",")]
F = [(m, se.sympify(c)) for m, c in d["formulas"]]; Sx = setup(T, S)
net = KS.network(ns, S); crn, sp_ = build_ext(net["conv"]); Sm = crn.nu_m - crn.nu_p
rng = np.random.default_rng(3); f, b = KS.rates(net, rng); Y, C = KS.positions(net, f, b); Th = KS.theta(net, Y, C, sp_)
names = KS.coords(net); li = {n: i for i, n in enumerate(names)}
# law matrix in the same coordinate order as kshare_univ (enzymes then U_t)
L = np.zeros((len(names), len(sp_))); fam = {s: t for t in range(T) for s in net["X"][t]}
enzname = {k: net["name"](k) for k in net["enz"]}
for j, s in enumerate(sp_):
    for part in s.split(":"):
        if part in fam: L[li[f"U{fam[part]}"], j] += 1
        for k, nm in enzname.items():
            if part == nm: L[li[f"z_{k}"], j] += 1
Wv = 0.83
info = {}
for t in range(T):
    for i in range(ns[t] + (1 if t == T - 1 else 0)): info[net["X"][t][i]] = (("X", t), Y[t][i])
for c, (t, i, kind, r) in enumerate(net["meta"]):
    if kind == "kin": nm = f"{net['name'](net['kin'][t][r])}:{net['X'][t][i]}"; info[nm] = (("C", t, r), C[c])
    else: nm = f"{KS.phos(t)}:{net['X'][t][i + 1]}"; info[nm] = (("FC", t), C[c])
conc = {s: np.exp(rng.normal()) for s in info}
enzs = net["enz"] + [f"T{t}" for t in range(T - 1)]; u = {e: np.exp(rng.normal()) for e in enzs}
x = dict(conc)
for e in enzs:
    nm = net["name"](e); x[nm] = u[e] + Wv * sum(conc[s] for s in info if s.startswith(nm + ":"))
lhs = np.linalg.det(L @ np.diag([x[s] for s in sp_]) @ Th)
bytype = {}
for s, (ty, _) in info.items(): bytype.setdefault(ty, []).append(s)
tot = 0.0
for m, e in F:
    labs = sorted(set(v for v in m if v[0] != "u"), key=str); mult = {v: m.count(v) for v in labs}
    us = [v[1] for v in m if v[0] == "u"]
    for ch in itertools.product(*[bytype.get(v[:-1], []) for v in labs]):
        if len(set(ch)) < len(ch): continue
        if any(labs[i][:-1] == labs[j][:-1] and mult[labs[i]] == mult[labs[j]] and sp_.index(ch[i]) > sp_.index(ch[j]) for i in range(len(labs)) for j in range(i + 1, len(labs))): continue
        sub = {se.Symbol("W"): Wv}
        for t in range(T - 1):
            for jj in range(Sx["m"][t]): sub[se.Symbol(f"k{t}_{jj}")] = Y[t][ns[t]][jj]
        mon = np.prod([u[k] for k in us]) if us else 1.0
        for v, s in zip(labs, ch):
            tag = {"X": "x", "FC": "f"}.get(v[0], f"c{v[2] if v[0] == 'C' else ''}"); t = v[1]
            for jj in range(Sx["m"][t]): sub[se.Symbol(f"{tag}{t}_{v[-1]}_{jj}")] = info[s][1][jj]
            mon *= conc[s] ** mult[v]
        tot += float(e.subs(sub)) * mon
print(f"(1) det(L X Theta) = {lhs:.12g}, sum of formulas = {tot:.12g}, rel. diff {abs(lhs - tot) / abs(lhs):.1e}", flush=True)
mp.mp.dps = 50; r = np.linalg.matrix_rank(Sm); agree = {1: 0, -1: 0}
for _ in range(15):
    f2, b2 = KS.rates(net, rng); Y2, C2 = KS.positions(net, f2, b2); Th2 = KS.theta(net, Y2, C2, sp_)
    Kt = f2[:, None] * crn.nu_p.T - b2[:, None] * crn.nu_m.T; xx = np.exp(rng.normal(0, 2, len(sp_)))
    ev = sorted(mp.eig(mp.matrix((Sm @ Kt) / xx[None, :]), left=False, right=False), key=lambda z: -abs(z))[:r]
    pr = mp.mpf(1)
    for z in ev: pr *= z
    agree[int(np.sign(np.linalg.det(L @ np.diag(xx) @ Th2))) * int(mp.sign(mp.re(pr))) * (-1) ** r] += 1
ref = symbolic(Sx, tuple(("u", e) for e in enzs) + (("X", T - 1, 1),), Rows(Sx))
print(f"(2) sign(det) * stable sign over random states: {agree}; reference coefficient {ref}", flush=True)
bad_tr = 0; bad_deg = 0
for m, e in F:
    es = sp.sympify(str(e)); syms = [s for s in es.free_symbols if str(s) != "W"]
    for s in syms:
        if sp.Poly(es, s).degree() > 1: bad_deg += 1; break
    for t in range(T):
        for jj in range(Sx["m"][t]):
            sh = {s: s + sp.Symbol("tt") for s in syms if str(s).endswith(f"_{jj}") and ((str(s)[0] == "k" and str(s)[1:].split("_")[0] == str(t)) or (str(s)[0] != "k" and str(s).split("_")[0][-1] == str(t)))}
            if sh and sp.expand(es.subs(sh, simultaneous=True) - es) != 0: bad_tr += 1
print(f"(3) formulas {len(F)}: not translation invariant (tier, coordinate) {bad_tr}; degree > 1 in some symbol {bad_deg}")
