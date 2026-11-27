"""Numerical validation of a cascade's universal formulas at arbitrary sizes: for random rates (-> positions via the rung
recursion) and random concentrations, compare sigma*det(L X R~) from the network kernel rows (casc_pos) with the sum over all
monomial instances of (universal coefficient at those positions) x (monomial value).  Usage: casc_validate_num.py pkl sizes [trials]"""
import sys, itertools, numpy as np, mpmath as mp, sympy as sp
from casc_pos import network, rows, laws, positions_from_rates
from casc_hull import load, W
mp.mp.dps = 60
path = sys.argv[1]; ns = [int(v) for v in sys.argv[2].split(",")]; trials = int(sys.argv[3]) if len(sys.argv) > 3 else 3
d, T, F, sig = load(path); phos = d["phos"]; net = network(ns, phos); sp_ = net["sp"]; L = laws(net)
X = net["X"]; kin = net["kin"]
enz = ["E1"] + net["P"] + [X[t][-1] for t in range(T - 1)]
enzname = {"E1": "E1"}; enzname.update({p: p for p in net["P"]}); enzname.update({X[t][-1]: f"K{t + 1}" for t in range(T - 1)})
def species_of(kind, t, i):
    if kind == "X": return X[t][i]
    if kind == "KX": return f"{kin[t]}:{X[t][i]}"
    return f"{phos[t]}:{X[t][i + 1]}"
R = {}
for t, n in enumerate(ns):
    R[("X", t)] = range(n + 1) if t == T - 1 else range(n); R[("KX", t)] = range(n); R[("PX", t)] = range(n)
comp = [(m, c, sorted({v for v in m if v[0] != "u"}, key=str), sorted([x for x in c.free_symbols if x != W], key=str)) for m, c in F]
fns = [sp.lambdify([W] + syms, c, "mpmath") for (m, c, labs, syms) in comp]
rng = np.random.default_rng(3); worst = 0
for trial in range(trials):
    sg = rng.choice([-1, 1], len(net["rungs"])); R2 = 2 * len(net["conv"]); J = np.zeros(R2)
    for k, (t, i, ck, cp) in enumerate(net["rungs"]):
        j = np.exp(rng.normal()) * sg[k]
        for c in (ck, cp): J[2 * c] = J[2 * c + 1] = j
    aa = np.abs(J) + np.exp(rng.normal(0, 1, R2)); f, b = (aa + J) / 2, (aa - J) / 2
    pos = positions_from_rates(net, f, b); Rw = rows(net, pos)
    Wv = mp.mpf(rng.uniform(0.5, 3)); xv = {s: mp.mpf(np.exp(rng.normal(0, 0.5))) for s in sp_ if s not in enz}
    uv = {E: mp.mpf(np.exp(rng.normal(0, 0.5))) for E in enz}
    full = dict(xv)
    for E in enz: full[E] = uv[E] + Wv * sum((xv[s] for s in sp_ if ":" in s and s.split(":")[0] == E), mp.mpf(0))
    M = mp.zeros(L.shape[0], L.shape[0])
    for j, s in enumerate(sp_):
        for a_ in range(L.shape[0]):
            if L[a_, j]:
                for b_ in range(L.shape[0]): M[a_, b_] += int(L[a_, j]) * full[s] * mp.mpf(float(Rw[s][b_]))
    lhs = sig * mp.det(M)
    P = {}
    for t, (x, p, q) in enumerate(pos):
        for i in range(len(x)): P[("X", t, i)] = x[i]
        for i in range(len(p)): P[("KX", t, i)] = p[i]; P[("PX", t, i)] = q[i]
        P[("kap", t)] = x[-1]
    rhs = mp.mpf(0); seen = set()
    for (m, c, labs, syms), fn in zip(comp, fns):
        for idx in itertools.product(*[R[(v[0], v[1])] for v in labs]):
            asg = dict(zip(labs, idx))
            if len({(v[0], v[1], i) for v, i in asg.items()}) < len(labs): continue
            mkey = tuple(sorted(((v[0], v[1], asg[v]) if v[0] != "u" else v) for v in m))
            if mkey in seen: continue
            seen.add(mkey)
            vals = []
            for s in syms:
                st = str(s)
                if st[0] == "k": vals.append(mp.mpf(float(P[("kap", int(st[1:]))]))); continue
                kind = {"x": "X", "p": "KX", "q": "PX"}[st[0]]; t, lab = map(int, st[1:].split("_"))
                vals.append(mp.mpf(float(P[(kind, t, asg[(kind, t, lab)])])))
            cv = fn(Wv, *vals) if syms else fn(Wv)
            mv = mp.mpf(1)
            for v in m: mv *= uv[[E for E in enz if enzname[E] == v[1]][0]] if v[0] == "u" else xv[species_of(v[0], v[1], asg[v])]
            rhs += cv * mv
    rel = abs(lhs - rhs) / max(abs(lhs), mp.mpf(1e-30)); worst = max(worst, float(rel))
    print(f"trial {trial}: det-side {mp.nstr(lhs, 12)}, formula-side {mp.nstr(rhs, 12)}, rel. diff {float(rel):.1e}", flush=True)
print(f"{path} sizes {ns}: worst relative difference {worst:.1e}")
