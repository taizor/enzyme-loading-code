"""Independent check of the doubly reversed mechanism at a NEW size, with the true Jacobian (no position algebra):
rates near the vertex combo V*, concentrations x = exp(tau * w) with the Newton weight of unsafe_vertex_proof.py,
free enzymes x_E = u_E + W * (bound), u_E = exp(-3 tau).  Reports loadings, sign of (-1)^r e_r and the top eigenvalue.
Usage: python3 rr_state_check.py n m W tau eps [dps]"""
import sys, numpy as np, mpmath as mp
from motif_pos import setup, laws
mp.mp.dps = int(sys.argv[6]) if len(sys.argv) > 6 else 120
n, m, Wv, tau, e = int(sys.argv[1]), int(sys.argv[2]), mp.mpf(sys.argv[3]), mp.mpf(sys.argv[4]), mp.mpf(sys.argv[5])
conv, A, B, K, crn, sp, rung = setup(n, m); N = len(sp); S = crn.nu_m - crn.nu_p; r = np.linalg.matrix_rank(S)
ix = {s: i for i, s in enumerate(sp)}; one = 1 - e
VERT = {"-1,-1,-2": (e, one, one, e), "-1,0,-2": (one, e, one, e)}
kinds = ["-1,-1,-2"] * n + ["-1,0,-2"] + ["-1,-1,-2"] * (m - 1)
convs_of_rung = [(i, n + i) for i in range(n)] + [(2 * n + k, 2 * n + m + k) for k in range(m)]
R = 2 * len(conv); G = [mp.mpf(1)] * R
for t_, kd in enumerate(kinds):
    g = VERT[kd]; ck, cp = convs_of_rung[t_]
    G[2 * ck], G[2 * ck + 1], G[2 * cp], G[2 * cp + 1] = g
f = [None] * R; b = [None] * R
for q in range(R):          # all rungs backward: net flux -1 on every reaction of the rung
    bb = -1 / (G[q] - 1); f[q], b[q] = G[q] * bb, bb
assert all(v > 0 for v in f + b)
w = {s: -3 for s in sp}
w["A0"] = 3; w[f"E1:A{n-1}"] = 1; w[f"{K}:B0"] = 1; w[f"P:B{m}"] = -1
x = [None] * N
for s in sp:
    if s not in ("E1", "P", K): x[ix[s]] = mp.e ** (tau * w[s])
for E in ("E1", "P", K):
    x[ix[E]] = mp.e ** (-3 * tau) + Wv * sum(x[ix[c]] for c in sp if c.startswith(E + ":"))
loads = {E: sum(x[ix[c]] for c in sp if c.startswith(E + ":")) / x[ix[E]] for E in ("E1", "P", K)}
J = mp.zeros(N, N)
for q in range(R):
    for jx in range(N):
        g = (f[q] * crn.nu_p[jx, q] - b[q] * crn.nu_m[jx, q]) / x[jx]
        if g == 0: continue
        for i in range(N):
            if S[i, q]: J[i, jx] += int(S[i, q]) * g
ev = mp.eig(J, left=False, right=False)
evs = sorted(ev, key=lambda z: -abs(z)); prod = mp.mpf(1)
for zz in evs[:r]: prod *= zz
a = m * (n + 2) - 1; Bq = (n - 1) * (m + 2); Cq = (2 * n - 1) * (m + 1); Wrr = (Bq + mp.sqrt(Bq * Bq + 4 * Cq)) / 2
print(f"({n},{m}): a = {a}, W_rr = {mp.nstr(Wrr, 8)}, W = {mp.nstr(Wv, 8)}; max loading {mp.nstr(max(loads.values()), 8)} (1/a = {mp.nstr(mp.mpf(1)/a, 8)})")
print("   sign of (-1)^r e_r:", int(mp.sign(mp.re(prod))) * (-1) ** r, "; largest real parts:",
      [mp.nstr(mp.re(zz), 6) for zz in sorted(ev, key=lambda z: -mp.re(z))[:2]])
