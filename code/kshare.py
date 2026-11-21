"""Kinase sharing on a T-tier path, general placement.  Tier t has forms X{t}_0..X{t}_{n_t}, its own phosphatase F{t},
and kinases: tier 0: K (if 0 in S) else an input kinase E; tier t >= 1: the top form of tier t-1 (enzyme name T{t-1})
plus K if t in S.  The first kinase of each tier is its base kinase E*_t.
Kernel (effective positions): free vectors z_E, z_K, z_F{t} (unit vectors) and the base forms z_{X t,0} = -z_{E*_t} + U_t.
Per tier the positions live in R^{m_t}, m_t = number of kinases of the tier, along d_{t,r} = z_{kinase r} - z_{F t}:
   form            -z_{E*} + U_t + y . d
   complex E_r:X    z_{E_r} - z_{E*} + U_t + c . d          (c on the segment of its rung)
   complex F_t:X    z_{F_t} - z_{E*} + U_t + c . d
   top form T_t     = form of tier t at its position kappa_t.
Rung: Delta = sum_r J_r e_r / (sum_r phi_r + beta_F), complexes at weight b2/sigma (see NOTES Nov 1 part 4).
Usage (check): python3 kshare.py "0,1,2" 2,1,1   (tiers with K, sizes)"""
import sys, itertools, numpy as np
from famlaws import build_ext
import os
_PH = os.environ.get("KS_PH")   # optional phosphatase per tier, e.g. "P,P" (shared) ; default F{t}
def phos(t):
    if _PH: return _PH.split(",")[t]
    return f"F{t}"
LET = "ABCDGHJLMNQRVY"   # P also excluded now (shared phosphatase name)   # no E, F, K, T, U (enzyme, phosphatase, kinase, top-form and law names); was "ABCDFGHJ" (tier 4 = F collided with F0.. at T >= 5)
def spec(T, S):
    kin = []
    for t in range(T):
        ks = (["K"] if 0 in S else ["E"]) if t == 0 else [f"T{t-1}"] + (["K"] if t in S else [])
        kin.append(ks)
    enz = (["E"] if 0 not in S else []) + ["K"] + list(dict.fromkeys(phos(t) for t in range(T)))
    if all(t not in S for t in range(T)): enz.remove("K")
    return kin, enz
def network(ns, S):
    T = len(ns); kin, enz = spec(T, S)
    X = [[f"{LET[t]}{i}" for i in range(n + 1)] for t, n in enumerate(ns)]
    name = lambda k: X[int(k[1:])][-1] if k[0] == "T" else k
    conv = []; meta = []                       # meta: (tier, rung, kind, route index)
    for t in range(T):
        for i in range(ns[t]):
            for r, k in enumerate(kin[t]):
                conv.append((name(k), X[t][i], X[t][i + 1])); meta.append((t, i, "kin", r))
            conv.append((phos(t), X[t][i + 1], X[t][i])); meta.append((t, i, "F", None))
    return dict(T=T, ns=ns, S=S, kin=kin, enz=enz, X=X, conv=conv, meta=meta, name=name)
def rates(net, rng, spread=1.5):
    J = np.zeros(len(net["conv"])); bykey = {}
    for c, (t, i, kind, r) in enumerate(net["meta"]): bykey.setdefault((t, i), []).append((c, kind))
    for (t, i), lst in bykey.items():
        ks = [c for c, k in lst if k == "kin"]; fs = [c for c, k in lst if k == "F"]
        js = rng.normal(size=len(ks)); J[ks] = js; J[fs] = js.sum()
    Jr = np.repeat(J, 2); a = np.abs(Jr) + np.exp(rng.normal(0, spread, len(Jr))); return (a + Jr) / 2, (a - Jr) / 2
def positions(net, f, b):
    """per tier: list of form positions y_i (arrays of dim m_t); complexes dict (conv index) -> c"""
    T = net["T"]; Y = []; C = {}
    def route(c):
        f1, b1, f2, b2 = f[2 * c], b[2 * c], f[2 * c + 1], b[2 * c + 1]; s = f1 + b2
        return f1 - b1, f1 * f2 / s, b1 * b2 / s, b2 / s
    rungs = {}
    for c, (t, i, kind, r) in enumerate(net["meta"]): rungs.setdefault((t, i), []).append((c, kind, r))
    for t in range(T):
        m = len(net["kin"][t]); y = [np.zeros(m)]
        for i in range(net["ns"][t]):
            lst = rungs[(t, i)]; Jv = np.zeros(m); den = 0.0
            for c, kind, r in lst:
                J, ph, be, w = route(c)
                if kind == "kin": Jv[r] = J; den += ph
                else: den += be
            y.append(y[-1] + Jv / den)
            for c, kind, r in lst:
                w = route(c)[3]
                C[c] = y[i] + w * (y[i + 1] - y[i]) if kind == "kin" else y[i + 1] + w * (y[i] - y[i + 1])
        Y.append(y)
    return Y, C
def coords(net):
    T = net["T"]; names = [f"z_{e}" for e in net["enz"]] + [f"U{t}" for t in range(T)]
    return names
def theta(net, Y, C, sp):
    T = net["T"]; nm = coords(net); D = len(nm); e = {n: np.eye(D)[i] for i, n in enumerate(nm)}
    z = {k: e[f"z_{k}"] for k in net["enz"]}
    R = {}
    for t in range(T):
        Es = net["kin"][t][0]; zE = z[Es]
        d = [z[k] - z[phos(t)] for k in net["kin"][t]]
        for i, s in enumerate(net["X"][t]):
            R[s] = -zE + e[f"U{t}"] + sum(Y[t][i][r] * d[r] for r in range(len(d)))
        z[f"T{t}"] = R[net["X"][t][-1]]
        # complexes
    for c, (t, i, kind, r) in enumerate(net["meta"]):
        Es = net["kin"][t][0]; zE = z[Es]; d = [z[k] - z[phos(t)] for k in net["kin"][t]]
        if kind == "kin": zc = z[net["kin"][t][r]]; S_ = net["X"][t][i]; enzn = net["name"](net["kin"][t][r])
        else: zc = z[phos(t)]; S_ = net["X"][t][i + 1]; enzn = phos(t)
        R[f"{enzn}:{S_}"] = zc - zE + e[f"U{t}"] + sum(C[c][q] * d[q] for q in range(len(d)))
    for k in net["enz"]: R[k] = z[k]
    return np.array([R[s] for s in sp])
if __name__ == "__main__":
    S = {int(x) for x in sys.argv[1].split(",") if x != ""}; ns = [int(x) for x in sys.argv[2].split(",")]
    net = network(ns, S); crn, sp = build_ext(net["conv"]); Sm = crn.nu_m - crn.nu_p
    rng = np.random.default_rng(4); worst = 0; ranks = set()
    for _ in range(100):
        f, b = rates(net, rng); Y, C = positions(net, f, b); Th = theta(net, Y, C, sp)
        Kt = f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T
        worst = max(worst, np.abs(Sm @ Kt @ Th).max() / np.abs(Sm @ Kt).max()); ranks.add(np.linalg.matrix_rank(Th))
    print(f"S = {sorted(S)}, ns = {ns}: species {len(sp)}, D = {len(coords(net))}, kernel residual {worst:.1e}, rank {ranks}, "
          f"null dim {Sm.shape[0] - np.linalg.matrix_rank(Sm @ (f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T))}")
