"""Build the actual steady state (rates near the vertex combo, concentrations from hunt_best_z.npy) and check the true
Jacobian at high precision: loadings, sign of (-1)^r e_r, leading eigenvalue."""
import sys, numpy as np, mpmath as mp
from motif_pos import setup, kernel, laws
from motif_vertex2 import load
mp.mp.dps = 80
nu, nd, Wv, e = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
kinds = sys.argv[5].split(";")
conv, A, B, K, crn, sp, rung = setup(nu, nd); N = len(sp); S = crn.nu_m - crn.nu_p; r = np.linalg.matrix_rank(S)
L = laws(sp, A, B, K); ix = {s: i for i, s in enumerate(sp)}
one = 1 - e
VERT = {"-1,-1,-2": (e, one, one, e), "-1,0,-2": (one, e, one, e), "1,0,-1": (1 + e, 1 / e, 1 / e, 1 + e),
        "1,1,-1": (1 / e, 1 + e, 1 / e, 1 + e), "1,0,0": (1 + e, 1 / e, 1 + e, 1 / e), "-1,0,-1": (one, e, e, one)}
G = np.ones(2 * len(conv)); sg = []
convs_of_rung = []
for i in range(nu): convs_of_rung.append((i, nu + i))
for k in range(nd): convs_of_rung.append((2 * nu + k, 2 * nu + nd + k))
for t, kd in enumerate(kinds):
    g = VERT[kd]; ck, cp = convs_of_rung[t]
    G[2 * ck], G[2 * ck + 1], G[2 * cp], G[2 * cp + 1] = g; sg.append(1 if g[0] > 1 else -1)
R = 2 * len(conv); f = np.zeros(R); b = np.zeros(R)
for q in range(R):
    j = sg[rung[q // 2]]; bb = j / (G[q] - 1); f[q], b[q] = G[q] * bb, bb
assert (f > 0).all() and (b > 0).all()
Th, pos = kernel(nu, nd, conv, A, B, K, sp, f, b)
conc, terms, allv, uniq, F, bad = load(nu, nd)
z = np.load("hunt_best_z.npy"); val = {c: mp.e ** mp.mpf(float(v)) for c, v in zip(conc, z)}
x = [None] * N
for s in sp:
    key = "x_" + s.replace(":", "_")
    if key in val: x[ix[s]] = val[key]
enzu = {"E1": "u_1", "P": "u_P", K: "u_K"}
for E, u in enzu.items():
    x[ix[E]] = val[u] + Wv * sum(x[ix[c]] for c in sp if c.startswith(E + ":"))
loads = {E: float(sum(x[ix[c]] for c in sp if c.startswith(E + ":")) / x[ix[E]]) for E in enzu}
J = mp.zeros(N, N)
for q in range(R):
    for jx in range(N):
        g = (mp.mpf(f[q]) * crn.nu_p[jx, q] - mp.mpf(b[q]) * crn.nu_m[jx, q]) / x[jx]
        if g == 0: continue
        for i in range(N):
            if S[i, q]: J[i, jx] += int(S[i, q]) * g
ev = mp.eig(J, left=False, right=False)
evs = sorted(ev, key=lambda z: -abs(z)); prod = mp.mpf(1)
for zz in evs[:r]: prod *= zz
print(f"loadings {loads}; max {max(loads.values()):.6f} vs 1/9 = {1/9:.6f}")
print("sign of (-1)^r e_r:", mp.sign(mp.re(prod)) * (-1) ** r)
top = sorted(ev, key=lambda z: -mp.re(z))[:3]
print("largest real parts:", [mp.nstr(zz, 8) for zz in top])
# steady-state check: S * (f*m+ - b*m-) with rate constants k = f / prod(x^nu+): fluxes are f,b by construction
