"""Independent check of kinase-sharing mechanisms with the explicit kernel (kshare.theta at limit positions), no universal
formulas.  A mechanism = (target monomial, vertex assignment) as printed by kshare_unsafe.py, given here as a python literal
file.  Each tier runs straight from the start corner to the end corner read off the assignment; every form k sits at
start + (k/n)(end - start); a complex sits at its rung's start unless it is a target species placed at the end corner.
Concentrations exp(tau * weight) (targets 100 - i, others -1), [E] = u_E + W sum of E's complexes; sign of det(L X Theta)
at W = 0.98 K and 1.02 K (60 digits).  Usage: kshare_mech_check.py mech.py ns tau"""
import sys, ast, itertools, numpy as np, mpmath as mp, sympy as sp
from famlaws import build_ext
import kshare as KS
mp.mp.dps = int(__import__("os").environ.get("DPS", "60"))
spec_ = ast.literal_eval(open(sys.argv[1]).read()); ns = [int(x) for x in sys.argv[2].split(",")]; tau = float(sys.argv[3])
S = set(spec_["S"]); T = len(ns); net = KS.network(ns, S); crn, sp_ = build_ext(net["conv"])
names = KS.coords(net); li = {n: i for i, n in enumerate(names)}
fam = {s: t for t in range(T) for s in net["X"][t]}; enzname = {k: net["name"](k) for k in net["enz"]}
L = mp.matrix(len(names), len(sp_))
for j, s in enumerate(sp_):
    for part in s.split(":"):
        if part in fam: L[li[f"U{fam[part]}"], j] += 1
        for k, nm in enzname.items():
            if part == nm: L[li[f"z_{k}"], j] += 1
nsym = {f"n{t}": ns[t] for t in range(T)}
for mech in spec_["mechs"]:
    K = float(sp.sympify(mech["K"]).subs({sp.Symbol(k): v for k, v in nsym.items()}))
    assign = {k: tuple(float(sp.sympify(str(x)).subs({sp.Symbol(a): b for a, b in nsym.items()})) for x in v) for k, v in mech["vertex"].items()}
    # per tier: start/end corners
    corners = {}
    for t in range(T):
        n = ns[t]; cs = [(0.0,), (float(n),)] if len(net["kin"][t]) == 1 else [(0.0, 0.0), (float(n), 0.0), (0.0, float(n))]
        used = [(h, c) for (h, tt), c in assign.items() if tt == t]
        best = None
        for st, en in itertools.permutations(range(len(cs)), 2):
            ok = all((c == cs[en]) if h[0] == "k" else (c in (cs[st], cs[en])) for h, c in used)
            ok = ok and all(not (h[0] == "x" and c == cs[en] and t != T - 1) for h, c in used)
            if ok: best = (np.array(cs[st]), np.array(cs[en])); break
        corners[t] = best if best is not None else (np.array(cs[0]), np.array(cs[1]))
    Y = [[corners[t][0] + (k / ns[t]) * (corners[t][1] - corners[t][0]) for k in range(ns[t] + 1)] for t in range(T)]
    Cpos = {}; target_at_end = {}
    for (h, t), c in assign.items():
        if h[0] in "cf": target_at_end[(h.split("_")[0], t)] = tuple(c) == tuple(corners[t][1])
    weight = {}
    tw = [100 - i for i in range(20)]
    tgt = mech["target"]; slot_species = {}
    for c, (t, i, kind, r) in enumerate(net["meta"]):
        if kind == "kin": key = f"c{r}{t}"; nm = f"{net['name'](net['kin'][t][r])}:{net['X'][t][i]}"
        else: key = f"f{t}"; nm = f"{KS.phos(t)}:{net['X'][t][i + 1]}"
        at_end = target_at_end.get((key, t), False)
        rung = ns[t] - 1 if at_end else 0
        Cpos[c] = Y[t][i + 1] if (at_end and i == rung) else Y[t][i]
        if (key, t) in target_at_end and i == rung: slot_species[("C" if key[0] == "c" else "FC", t) + ((int(key[1]),) if key[0] == "c" else ())] = nm
    Th = KS.theta(net, Y, Cpos, sp_)
    wts = mech["weights"]
    for i, v in enumerate(sorted(tgt, key=str)):
        tw[i] = wts[tuple(v)]
        if v[0] == "u": weight["u_" + v[1]] = tw[i]
        elif v[0] == "X":
            k = 0 if tuple(assign.get((f"x{v[1]}_{v[2]}", v[1]), corners[v[1]][0])) == tuple(corners[v[1]][0]) else ns[v[1]]
            weight[net["X"][v[1]][k]] = tw[i]
        else: weight[slot_species[v[:-1]]] = tw[i]
    out = []
    for fac in (0.98, 1.02):
        Wv = mp.mpf(fac) * K; x = {}
        for s in sp_:
            if s in enzname.values() or s in [net["X"][t][-1] for t in range(T - 1)]: continue
            x[s] = mp.e ** (tau * weight.get(s, mech.get('other', -1)))
        allenz = dict(enzname); allenz.update({f"T{t}": net["X"][t][-1] for t in range(T - 1)})
        for k, nm in allenz.items():
            x[nm] = mp.e ** (tau * weight.get("u_" + k, mech.get("other", -1))) + Wv * sum(x[c] for c in sp_ if c.startswith(nm + ":"))
        d = mp.det(L * mp.diag([x[s] for s in sp_]) * mp.matrix(Th.tolist()))
        out.append(f"{fac:.2f}K: {int(mp.sign(d)):+d}")
    print(f"S = {sorted(S)} ns = {ns} form {mech['K']} (K = {K:g}), tau {tau}: " + ", ".join(out), flush=True)
