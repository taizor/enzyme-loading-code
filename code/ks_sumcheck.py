"""Sum check without stored formulas: sum over all matchable patterns (kshare_gen) and all assignments of actual species of
coefficient(at the actual positions, kshare_univ.numeric) * monomial  ==  det(L X Theta) at a random state of the network.
Usage: ks_sumcheck.py T "S" ns [seed]"""
import sys, itertools, time, numpy as np
from famlaws import build_ext
import kshare as KS, kshare_univ as U, kshare_gen as GEN
T = int(sys.argv[1]); S = {int(x) for x in sys.argv[2].split(",")}; ns = [int(x) for x in sys.argv[3].split(",")]
seed = int(sys.argv[4]) if len(sys.argv) > 4 else 3
Sx = U.setup(T, S); net = KS.network(ns, S); crn, sp_ = build_ext(net["conv"])
rng = np.random.default_rng(seed); f, b = KS.rates(net, rng); Y, C = KS.positions(net, f, b); Th = KS.theta(net, Y, C, sp_)
names = KS.coords(net); li = {n: i for i, n in enumerate(names)}
L = np.zeros((len(names), len(sp_))); fam = {s: t for t in range(T) for s in net["X"][t]}
enzname = {k: net["name"](k) for k in net["enz"]}
for j, s in enumerate(sp_):
    for part in s.split(":"):
        if part in fam: L[li[f"U{fam[part]}"], j] += 1
        for k, nm in enzname.items():
            if part == nm: L[li[f"z_{k}"], j] += 1
Wv = 0.83; info = {}
for t in range(T):
    for i in range(ns[t] + (1 if t == T - 1 else 0)): info[net["X"][t][i]] = (("X", t), Y[t][i])
for c, (t, i, kind, r) in enumerate(net["meta"]):
    if kind == "kin": nm = f"{net['name'](net['kin'][t][r])}:{net['X'][t][i]}"; info[nm] = (("C", t, r), C[c])
    else: nm = f"{KS.phos(t)}:{net['X'][t][i + 1]}"; info[nm] = (("FC", t), C[c])
conc = {s: np.exp(rng.normal(0, 0.5)) for s in info}
enzs = net["enz"] + [f"T{t}" for t in range(T - 1)]; u = {e: np.exp(rng.normal(0, 0.5)) for e in enzs}
x = dict(conc)
for e in enzs:
    nm = net["name"](e); x[nm] = u[e] + Wv * sum(conc[s] for s in info if s.startswith(nm + ":"))
lhs = np.linalg.det(L @ np.diag([x[s] for s in sp_]) @ Th)
bytype = {}
for s, (ty, _) in info.items(): bytype.setdefault(ty, []).append(s)
kap = {f"k{t}_{j}": Y[t][ns[t]][j] for t in range(T - 1) for j in range(Sx["m"][t])}
t0 = time.time(); tot = 0.0; npat = 0
for m in GEN.gen(Sx):
    npat += 1
    labs = sorted(set(v for v in m if v[0] != "u"), key=str); mult = {v: m.count(v) for v in labs}
    us = [v[1] for v in m if v[0] == "u"]
    for ch in itertools.product(*[bytype.get(v[:-1], []) for v in labs]):
        if len(set(ch)) < len(ch): continue
        if any(labs[i][:-1] == labs[j][:-1] and mult[labs[i]] == mult[labs[j]] and sp_.index(ch[i]) > sp_.index(ch[j])
               for i in range(len(labs)) for j in range(i + 1, len(labs))): continue
        num = dict(kap)
        for v, s in zip(labs, ch):
            tag = {"X": "x", "FC": "f"}.get(v[0], f"c{v[2] if v[0] == 'C' else ''}"); t = v[1]
            for jj in range(Sx["m"][t]): num[f"{tag}{t}_{v[-1]}_{jj}"] = float(info[s][1][jj])
        coef = U.numeric(Sx, m, U.Rows(Sx, num=num), Wv)
        mon = np.prod([u[k] for k in us]) if us else 1.0
        for v, s in zip(labs, ch): mon *= conc[s] ** mult[v]
        tot += coef * mon
print(f"T = {T}, S = {sorted(S)}, ns = {ns}: {npat} patterns; det(L X Theta) = {lhs:.12g}, sum = {tot:.12g}, "
      f"rel. diff {abs(lhs - tot) / abs(lhs):.1e} ({time.time()-t0:.0f}s)")
