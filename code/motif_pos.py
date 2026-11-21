"""Effective positions for the shared-phosphatase motif (n_up-site cycle E1/P on A_0..A_nu, n_down-site cycle
K = A_nu / P on B_0..B_nd).  Kernel of S K~ in the basis (theta1, delta1, uA, uB):
 E1 (1,0,0,0); P (1,-1,0,0); A_i (-1, a_i, 1, 0); E1:A_i (0, p_i, 1, 0); P:A_{i+1} (0, q_i, 1, 0);
 with D2 = z_K - z_P = (-2, a_top + 1, 1, 0):  B_k = -z_K + b_k D2 + uB;  K:B_k = pb_k D2 + uB;  P:B_{k+1} = qb_k D2 + uB."""
import sys, numpy as np, mpmath as mp
from famlaws import build_ext
from face_gen import motif
mp.mp.dps = 50

def rung_pos(G1, G2, G3, G4):
    GE, GF = G1 * G2, G3 * G4; y = (GF - 1) / (GE * GF - 1)
    return (GE - 1) * y, (G1 - 1) * y, G3 * (GE * y - 1) - y      # Delta, p - s, q - s

def chain(nr, Gs):
    s = [0.0]; p = []; q = []
    for i in range(nr):
        D, dp, dq = rung_pos(*Gs[i]); p.append(s[-1] + dp); q.append(s[-1] + dq); s.append(s[-1] + D)
    return np.array(s), np.array(p), np.array(q)

def setup(nu, nd):
    conv, A, B, K = motif(nu, nd); crn, sp = build_ext(conv)
    nconv = len(conv)
    # rung of each conversion: upstream rung i: conv i (E1) and nu + i (P); downstream rung k: 2nu + k (K) and 2nu + nd + k (P)
    rung = list(range(nu)) + list(range(nu)) + [nu + k for k in range(nd)] + [nu + k for k in range(nd)]
    return conv, A, B, K, crn, sp, rung

def rates(nu, nd, conv, rung, sg, rng, spread=2.0):
    R = 2 * len(conv); j = np.exp(rng.normal(0, 1, nu + nd)) * sg
    J = np.array([j[rung[q // 2]] for q in range(R)])
    a = np.abs(J) + np.exp(rng.normal(0, spread, R)); return (a + J) / 2, (a - J) / 2

def kernel(nu, nd, conv, A, B, K, sp, f, b):
    G = f / b
    up = [(G[2 * i], G[2 * i + 1], G[2 * (nu + i)], G[2 * (nu + i) + 1]) for i in range(nu)]
    o = 2 * nu
    dn = [(G[2 * (o + k)], G[2 * (o + k) + 1], G[2 * (o + nd + k)], G[2 * (o + nd + k) + 1]) for k in range(nd)]
    a, p, q = chain(nu, up); bs, pb, qb = chain(nd, dn)
    T = {"E1": np.array([1, 0, 0, 0.]), "P": np.array([1, -1, 0, 0.])}
    for i in range(nu + 1): T[A[i]] = np.array([-1, a[i], 1, 0.])
    for i in range(nu): T[f"E1:{A[i]}"] = np.array([0, p[i], 1, 0.]); T[f"P:{A[i+1]}"] = np.array([0, q[i], 1, 0.])
    zK = T[K]; D2 = zK - T["P"]; uB = np.array([0, 0, 0, 1.])
    for k in range(nd + 1): T[B[k]] = -zK + bs[k] * D2 + uB
    for k in range(nd): T[f"{K}:{B[k]}"] = pb[k] * D2 + uB; T[f"P:{B[k+1]}"] = qb[k] * D2 + uB
    return np.array([T[s] for s in sp]), dict(a=a, p=p, q=q, b=bs, pb=pb, qb=qb)

def laws(sp, A, B, K):
    L = np.zeros((4, len(sp)))
    for j, s in enumerate(sp):
        parts = s.split(":")
        if "E1" in parts: L[0, j] += 1
        if "P" in parts: L[1, j] += 1
        L[2, j] += sum(1 for t in parts if t in A)
        L[3, j] += sum(1 for t in parts if t in B)
    return L

if __name__ == "__main__":
    nu, nd = int(sys.argv[1]), int(sys.argv[2]); rng = np.random.default_rng(3)
    conv, A, B, K, crn, sp, rung = setup(nu, nd); N, R = crn.nu_p.shape; r = np.linalg.matrix_rank(crn.nu_m - crn.nu_p)
    L = laws(sp, A, B, K); S = crn.nu_m - crn.nu_p
    print("species", N, "rank", r, "laws ok:", np.abs(L @ S).max() == 0)
    agree = {1: 0, -1: 0}; kres = 0
    for t in range(200):
        sg = rng.choice([-1, 1], nu + nd); f, b = rates(nu, nd, conv, rung, sg, rng)
        Th, _ = kernel(nu, nd, conv, A, B, K, sp, f, b)
        Kt = f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T
        kres = max(kres, np.abs(S @ Kt @ Th).max() / np.abs(S @ Kt).max())
        if t < 40:
            x = np.exp(rng.normal(0, 2, N))
            J = mp.matrix((S @ Kt) / x[None, :])
            ev = sorted(mp.eig(J, left=False, right=False), key=lambda z: -abs(z))[:r]
            pr = mp.mpf(1)
            for z in ev: pr *= z
            sgn = int(mp.sign(mp.re(pr))) * (-1) ** r
            d = np.linalg.det(L @ np.diag(x) @ Th)
            agree[int(np.sign(d)) * sgn] += 1
    print(f"({nu},{nd}): kernel residual {kres:.1e}; sign(det LXR)*stable-sign: +1 in {agree[1]}, -1 in {agree[-1]}")
