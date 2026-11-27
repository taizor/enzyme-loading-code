"""Effective positions for a general linear cascade of distributive cycles with arbitrary phosphatase assignment.

Tier t (t = 0..T-1) has substrate forms X^t_0..X^t_{n_t}; its kinase is E1 (t = 0) or the top form X^{t-1}_{n_{t-1}}
(t >= 1); its phosphatase is phos[t] (names may repeat = sharing).
Kernel coordinates: theta, one d_j per distinct phosphatase, one u_t per tier.
  z_E1 = e_theta,  z_Pj = e_theta - e_dj,  delta_t = z_{K_t} - z_{P(t)},
  free X^t_i = -z_{K_t} + x_i delta_t + u_t,  K_t:X^t_i = p_i delta_t + u_t,  P(t):X^t_{i+1} = q_i delta_t + u_t,
  with (x, p, q) the rung recursion of Theorem 2' (motif_pos.chain); z_{K_{t+1}} = row of X^t_top.
Verification (main): residual of S K~ Theta, rank, and sign agreement of det(L X Theta) with the stable sign."""
import sys, numpy as np, mpmath as mp
from famlaws import build_ext
from motif_pos import chain
LET = "ABCDFGHJ"   # skips "E" so tier names never collide with the input kinase "E1" (bug for T >= 5 before Oct 30)

def network(ns, phos):
    T = len(ns); X = [[f"{LET[t]}{i}" for i in range(n + 1)] for t, n in enumerate(ns)]
    kin = ["E1"] + [X[t][-1] for t in range(T - 1)]
    conv = []; rungs = []
    for t in range(T):
        for i in range(ns[t]):
            conv.append((kin[t], X[t][i], X[t][i + 1])); ck = len(conv) - 1
            conv.append((phos[t], X[t][i + 1], X[t][i])); cp = len(conv) - 1
            rungs.append((t, i, ck, cp))
    crn, sp = build_ext(conv)
    return dict(ns=ns, phos=phos, X=X, kin=kin, conv=conv, rungs=rungs, crn=crn, sp=sp, T=T,
                P=sorted(set(phos)))

def coords(net):
    names = ["theta"] + [f"d_{p}" for p in net["P"]] + [f"u_{LET[t]}" for t in range(net["T"])]
    return names

def rows(net, pos, kappa_free=None):
    """pos[t] = (x array, p array, q array); returns dict species -> row vector (numpy or sympy-compatible lists)."""
    D = 1 + len(net["P"]) + net["T"]; e = lambda k: np.eye(D)[k]
    z = {"E1": e(0)}
    for j, p in enumerate(net["P"]): z[p] = e(0) - e(1 + j)
    R = {"E1": z["E1"]}; R.update({p: z[p] for p in net["P"]})
    zK = z["E1"]
    for t in range(net["T"]):
        x, p, q = pos[t]; d = zK - z[net["phos"][t]]; u = e(1 + len(net["P"]) + t); K = net["kin"][t]
        for i, s in enumerate(net["X"][t]): R[s] = -zK + x[i] * d + u
        for i in range(net["ns"][t]):
            R[f"{K}:{net['X'][t][i]}"] = p[i] * d + u
            R[f"{net['phos'][t]}:{net['X'][t][i + 1]}"] = q[i] * d + u
        zK = R[net["X"][t][-1]]
    return R

def laws(net):
    sp = net["sp"]; names = ["E1"] + net["P"] + [LET[t] for t in range(net["T"])]
    L = np.zeros((len(names), len(sp)))
    fam = {s: t for t in range(net["T"]) for s in net["X"][t]}
    for j, s in enumerate(sp):
        parts = s.split(":")
        if "E1" in parts: L[0, j] += 1
        for k, p in enumerate(net["P"]):
            if p in parts: L[1 + k, j] += 1
        for part in parts:
            if part in fam: L[1 + len(net["P"]) + fam[part], j] += 1
    return L

def positions_from_rates(net, f, b):
    G = f / b; pos = []
    for t in range(net["T"]):
        Gs = [(G[2 * ck], G[2 * ck + 1], G[2 * cp], G[2 * cp + 1]) for (tt, i, ck, cp) in net["rungs"] if tt == t]
        pos.append(chain(net["ns"][t], Gs))
    return pos

if __name__ == "__main__":
    ns = [int(v) for v in sys.argv[1].split(",")]; phos = sys.argv[2].split(",")
    net = network(ns, phos); crn, sp = net["crn"], net["sp"]; S = crn.nu_m - crn.nu_p
    r = np.linalg.matrix_rank(S); N = len(sp); L = laws(net); D = L.shape[0]
    print(f"ns={ns} phos={phos}: species {N}, rank {r}, laws {D}, laws conserved: {np.abs(L @ S).max() == 0}, N - r = {N - r}")
    rng = np.random.default_rng(7); kres = 0; agree = {1: 0, -1: 0}; mp.mp.dps = 50
    nrung = len(net["rungs"])
    for trial in range(120):
        sg = rng.choice([-1, 1], nrung); R2 = 2 * len(net["conv"])
        J = np.zeros(R2)
        for k, (t, i, ck, cp) in enumerate(net["rungs"]):
            j = np.exp(rng.normal()) * sg[k]
            for c in (ck, cp): J[2 * c] = J[2 * c + 1] = j
        aa = np.abs(J) + np.exp(rng.normal(0, 2, R2)); f, b = (aa + J) / 2, (aa - J) / 2
        Rw = rows(net, positions_from_rates(net, f, b)); Th = np.array([Rw[s] for s in sp])
        Kt = f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T
        kres = max(kres, np.abs(S @ Kt @ Th).max() / np.abs(S @ Kt).max())
        if trial < 40:
            x = np.exp(rng.normal(0, 2, N)); Jm = mp.matrix((S @ Kt) / x[None, :])
            ev = sorted(mp.eig(Jm, left=False, right=False), key=lambda z: -abs(z))[:r]
            pr = mp.mpf(1)
            for zz in ev: pr *= zz
            sgn = int(mp.sign(mp.re(pr))) * (-1) ** r
            d = np.linalg.det(L @ np.diag(x) @ Th); agree[int(np.sign(d)) * sgn] += 1
    print(f"   kernel residual {kres:.1e}; rank Theta {np.linalg.matrix_rank(Th)}; sign(det L X Theta) * stable sign: {agree}")
