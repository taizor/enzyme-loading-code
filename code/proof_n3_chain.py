"""Adversarial audit of every intermediate inequality in the n = 3 proof (uniform forward driving).
Each check returns a 'violation' value that must stay < 0 (or <= 0); CMA-ES maximises it."""
import sys, numpy as np, cma
from proof_n3 import forms, g
n = 3; R = 4 * n


def unpack(p):
    m = np.exp(np.clip(p[:n], -12, 12)); gam = 1 + np.exp(np.clip(p[n:n + R], -18, 18))
    rung = np.array([i for i in range(n) for _ in range(2)] + [i for i in range(n) for _ in range(2)])
    J = m[rung]; b = J / (gam - 1); f = gam * b
    return f, b, m


def checks(p):
    f, b, m = unpack(p)
    S1, S2, S3, D = forms(n, f, b)
    PS, PC, PCp, Dl, e, h, t1, t2, t3, t4, sig = D
    out = {}
    nb = lambda S: max(S[i, k] for i in range(n) for k in range(n) if abs(i - k) <= 1) / np.abs(S).max()
    out["L2_F1"], out["L2_F2"], out["L2_F3"] = nb(S1), nb(S2), nb(S3)
    a0 = Dl[0] - (PC[0] - PS[0]); gm2 = 1 + (PCp[2] - PS[2])
    out["L3_alpha0"] = a0 - g(h[0]); out["L3_gamma2"] = gm2 - Dl[2]; out["L3_Delta2"] = Dl[2] - g(e[2]); out["L3_Delta0"] = Dl[0] - g(h[0])
    # C1 chain
    X, Y = h[2] * e[0], h[0] * e[2]; s = a0 + gm2 - 1
    out["C1_S02"] = (S1[0, 2] - 0.5 * (X * s - 2 * Y)) / (abs(S1).max())
    out["C1_diag"] = max(abs(S1[0, 0]) * -1 + h[0] * e[0], -abs(S1[2, 2]) + h[2] * e[2]) / abs(S1).max()
    out["C1_s"] = s - 2 * np.sqrt(Y)
    # C2 chain
    kap2 = ((t2[2] + t3[2]) / 2 * Dl[2] + h[2] * gm2) / (e[2] + 2 * h[2]); s2 = a0 + kap2 - 1
    X2, Y2 = e[0] * (e[2] + 2 * h[2]), e[2] * (e[0] + 2 * h[0])
    out["C2_S02"] = (S2[0, 2] - 0.5 * (X2 * s2 - 2 * Y2)) / abs(S2).max()
    out["C2_diag"] = max(-abs(S2[0, 0]) + e[0] * (2 - Dl[0]) * (e[0] + 2 * h[0]), -abs(S2[2, 2]) + e[2] * (2 - Dl[2]) * (e[2] + 2 * h[2])) / abs(S2).max()
    out["C2_s"] = s2 - g(e[2]); out["C2_ratio"] = X2 / Y2 - (1 + 2 / e[2])
    # C3 chain
    lam0 = (Dl[0] * (t1[0] + t2[0] / 2 + t4[0] / 2) - e[0] * (PC[0] - PS[0])) / (2 * e[0] + h[0]); s3 = lam0 + gm2 - 1
    X3, Y3 = h[2] * (2 * e[0] + h[0]), h[0] * (2 * e[2] + h[2])
    out["C3_S02"] = (S3[0, 2] - 0.5 * (X3 * s3 - 2 * Y3)) / abs(S3).max()
    out["C3_diag"] = max(-abs(S3[0, 0]) + h[0] * (2 * e[0] + h[0]) * (2 - Dl[0]), -abs(S3[2, 2]) + h[2] * (2 * e[2] + h[2]) * (2 - Dl[2])) / abs(S3).max()
    out["C3_s"] = s3 - g(h[0]); out["C3_ratio"] = X3 / Y3 - (1 + 2 / h[0])
    return out


keys = list(checks(np.zeros(n + R)).keys())
for key in keys:
    best = -np.inf
    for rs in range(4):
        es = cma.CMAEvolutionStrategy(np.random.default_rng(rs).normal(0, 3, n + R), 3.0, {"maxfevals": 8000, "verbose": -9, "seed": rs + 1})
        while not es.stop():
            Z = es.ask(); es.tell(Z, [-checks(z)[key] for z in Z])
        best = max(best, -es.result.fbest)
    print(f"  {key:10s}: adversarial max violation {best:+.3e}", flush=True)
