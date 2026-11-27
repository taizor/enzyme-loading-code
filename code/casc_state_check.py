"""True-Jacobian check of cascade mechanisms: rates near a box-vertex combination, x = exp(tau * w) (Newton weight),
free enzymes x_E = u_E + W * (bound), u_E = exp(tau * w_u).  Also random safe-side sampling.
Usage: python3 casc_state_check.py ns phos mech W tau eps   (mech in F1..F4 for the 3-tier single-P cascade)
       python3 casc_state_check.py ns phos random W nsamples"""
import sys, numpy as np, mpmath as mp
from casc_pos import network, positions_from_rates
mp.mp.dps = 150
VERT = lambda e: {(-1, -1, -2): (e, 1 - e, 1 - e, e), (-1, 0, -2): (1 - e, e, 1 - e, e), (1, 0, -1): (1 + e, 1 / e, 1 / e, 1 + e),
                  (1, 1, -1): (1 / e, 1 + e, 1 / e, 1 + e), (1, 0, 0): (1 + e, 1 / e, 1 + e, 1 / e), (-1, 0, -1): (1 - e, e, e, 1 - e)}
def mixed(ns): return [(1, 0, -1)] * ns[0] + [(-1, 0, -2)] * ns[1] + [(1, 1, -1)] * ns[2]
def fwd(ns): return [(1, 0, -1)] * ns[0] + [(1, 0, -1)] * ns[1] + [(1, 0, 0)] * ns[2]
def spec(net, k):
    X = net["X"]; ns = net["ns"]; K1, K2 = X[0][-1], X[1][-1]
    nm = {("X", 0, 0): X[0][0], ("X", 1, 0): X[1][0], ("X", 2, 0): X[2][0], ("X", 2, "N"): X[2][-1],
          ("KX", 0, 0): f"E1:{X[0][0]}", ("KX", 1, 0): f"{K1}:{X[1][0]}", ("KX", 2, "top"): f"{K2}:{X[2][ns[2] - 1]}",
          ("PX", 0, 0): f"P:{X[0][1]}", ("PX", 1, 0): f"P:{X[1][1]}", ("PX", 2, 0): f"P:{X[2][1]}", ("PX", 2, "top"): f"P:{X[2][-1]}",
          ("u", "E1"): "u_E1"}
    W8 = {"F1": ({("X", 0, 0): 2, ("KX", 0, 0): 1, ("KX", 1, 0): 1, ("KX", 2, "top"): 0, ("PX", 2, 0): -1}, -2, mixed),
          "F2": ({("u", "E1"): 2, ("X", 1, 0): 2, ("KX", 2, "top"): 1, ("PX", 0, 0): -1, ("PX", 2, 0): 0}, -2, mixed),
          "F3": ({("u", "E1"): 2, ("X", 2, "N"): 2, ("PX", 2, 0): 1, ("KX", 1, 0): -1, ("PX", 0, 0): 0}, -2, mixed),
          "F4": ({("u", "E1"): 3, ("X", 2, 0): 3, ("PX", 2, "top"): 1, ("PX", 0, 0): -1, ("PX", 1, 0): -1}, -3, fwd)}[k]
    return {nm[s]: w for s, w in W8[0].items()}, W8[1], W8[2]
def rates(net, combo, e):
    R2 = 2 * len(net["conv"]); G = [None] * R2; sg = [None] * R2
    for k, (t, i, ck, cp) in enumerate(net["rungs"]):
        g = VERT(e)[combo[k]]; G[2 * ck], G[2 * ck + 1], G[2 * cp], G[2 * cp + 1] = g
        for c in (ck, cp): sg[2 * c] = sg[2 * c + 1] = 1 if combo[k][0] > 0 else -1
    f = [None] * R2; b = [None] * R2
    for q in range(R2):
        bb = sg[q] / (G[q] - 1); f[q], b[q] = G[q] * bb, bb
    assert all(v > 0 for v in f + b)
    return f, b
def jac_sign(net, f, b, x):
    crn = net["crn"]; S = crn.nu_m - crn.nu_p; N = len(net["sp"]); r = np.linalg.matrix_rank(S)
    J = mp.zeros(N, N)
    for q in range(S.shape[1]):
        for jx in range(N):
            g = (f[q] * crn.nu_p[jx, q] - b[q] * crn.nu_m[jx, q]) / x[jx]
            if g == 0: continue
            for i in range(N):
                if S[i, q]: J[i, jx] += int(S[i, q]) * g
    ev = mp.eig(J, left=False, right=False); evs = sorted(ev, key=lambda z: -abs(z)); pr = mp.mpf(1)
    for zz in evs[:r]: pr *= zz
    return int(mp.sign(mp.re(pr))) * (-1) ** r, sorted(ev, key=lambda z: -mp.re(z))[0]
def build_x(net, Wv, base, uval):
    sp_ = net["sp"]; ix = {s: i for i, s in enumerate(sp_)}; x = [None] * len(sp_)
    enz = ["E1"] + net["P"] + [net["X"][t][-1] for t in range(net["T"] - 1)]
    for s in sp_:
        if s not in enz: x[ix[s]] = base[s]
    for E in enz:
        x[ix[E]] = uval[E] + Wv * sum(x[ix[c]] for c in sp_ if ":" in c and c.split(":")[0] == E)
    loads = {E: sum(x[ix[c]] for c in sp_ if ":" in c and c.split(":")[0] == E) / x[ix[E]] for E in enz}
    return x, loads
if __name__ == "__main__":
    ns = [int(v) for v in sys.argv[1].split(",")]; phos = sys.argv[2].split(","); net = network(ns, phos)
    if sys.argv[3] != "random":
        k = sys.argv[3]; Wv, tau, e = mp.mpf(sys.argv[4]), mp.mpf(sys.argv[5]), mp.mpf(sys.argv[6])
        w, other, cb = spec(net, k); f, b = rates(net, cb(ns), e)
        enz = ["E1"] + net["P"] + [net["X"][t][-1] for t in range(net["T"] - 1)]
        base = {s: mp.e ** (tau * w.get(s, other)) for s in net["sp"]}
        uval = {E: mp.e ** (tau * w.get(f"u_{E}", other)) for E in enz}
        x, loads = build_x(net, Wv, base, uval); sgn, top = jac_sign(net, f, b, x)
        print(f"{ns} {k} W = {mp.nstr(Wv, 8)}: max loading {mp.nstr(max(loads.values()), 8)}; stable sign: {sgn}; top eigenvalue real part {mp.nstr(mp.re(top), 6)}")
    else:
        Wv, nsamp = mp.mpf(sys.argv[4]), int(sys.argv[5]); rng = np.random.default_rng(11); cnt = {1: 0, -1: 0}
        enz = ["E1"] + net["P"] + [net["X"][t][-1] for t in range(net["T"] - 1)]
        for s_ in range(nsamp):
            R2 = 2 * len(net["conv"]); J = np.zeros(R2)
            for (t, i, ck, cp) in net["rungs"]:
                j = np.exp(rng.normal()) * rng.choice([-1, 1])
                for c in (ck, cp): J[2 * c] = J[2 * c + 1] = j
            aa = np.abs(J) + np.exp(rng.normal(0, 3, R2)); f = [mp.mpf(v) for v in (aa + J) / 2]; b = [mp.mpf(v) for v in (aa - J) / 2]
            base = {s: mp.e ** mp.mpf(rng.normal(0, 4)) for s in net["sp"]}; uval = {E: mp.e ** mp.mpf(rng.normal(0, 4)) for E in enz}
            x, loads = build_x(net, Wv, base, uval); sgn, _ = jac_sign(net, f, b, x); cnt[sgn] += 1
        print(f"{ns} random states, every loading <= 1/{mp.nstr(Wv, 6)}: stable sign {cnt[1]}, wrong sign {cnt[-1]}")
