"""Continuation with the calibrated objective evaluated in mpmath (40 digits) so parameter spreads e^{±30} are safe.
value = (-1)^r sign(e_r) * |sum_U dl detRt[U] x^U| / sum_U |...|  ;  e_r = det(V^T M V)."""
import os, sys, itertools, numpy as np, mpmath as mp
from scipy.linalg import null_space
NETF, start, lams = sys.argv[1], sys.argv[2], [float(v) for v in sys.argv[3:]]
BND = float(os.environ.get("BND", "25")); mp.mp.dps = int(os.environ.get("DPS", "40"))
sys.argv = ["hunt2.py", NETF, "none", "0"]
exec(open("hunt2.py").read().split('if stage == "core":')[0])
import cma
n = crn.Sp; r = np.linalg.matrix_rank(crn.S); kk = L.shape[0]; R = crn.R
Us = [U for U in itertools.combinations(range(n), kk) if abs(np.linalg.det(L[:, list(U)])) > 1e-9]
dl = [int(round(np.linalg.det(L[:, list(U)]))) for U in Us]
ix = {s: i for i, s in enumerate(sp)}
enz = sorted({s.split(":")[0] for s in sp if ":" in s}); cpl = {E: [ix[s] for s in sp if s.startswith(E + ":")] for E in enz}
free = [i for i, s in enumerate(sp) if s not in enz]
KER = mp.matrix(crn.ker.tolist()); V = mp.matrix(null_space(L).tolist())
NUP = mp.matrix(crn.nu_p.tolist()); NUM = mp.matrix(crn.nu_m.tolist()); S = mp.matrix(crn.S.tolist())
LOAD = lams[0]


def state(p):
    c = lambda v: mp.e ** mp.mpf(float(np.clip(v, -BND, BND)))
    J = KER * mp.matrix([mp.mpf(float(v)) for v in p[:k]])
    a = [abs(J[i]) * (1 + c(p[k + i])) for i in range(R)]
    f = [(a[i] + J[i]) / 2 for i in range(R)]; b = [(a[i] - J[i]) / 2 for i in range(R)]
    x = [mp.mpf(0)] * n
    for j, i in enumerate(free): x[i] = c(p[k + R + j])
    for j, E in enumerate(enz): x[ix[E]] = sum(x[cc] for cc in cpl[E]) / LOAD + c(p[k + R + len(free) + j])
    return f, b, x


def val(p):
    f, b, x = state(p)
    Kt = mp.matrix(R, n)
    for i in range(R):
        for j in range(n): Kt[i, j] = f[i] * NUP[j, i] - b[i] * NUM[j, i]
    N = S * Kt
    M = N.copy()
    for j in range(n):
        for i in range(n): M[i, j] = N[i, j] / x[j]
    er = mp.det(V.T * M * V)
    U_, Sv, Vt = mp.svd_r(N)
    order = sorted(range(n), key=lambda i: Sv[i])[:kk]
    Rt = mp.matrix(n, kk)
    for c_, i in enumerate(order):
        for s in range(n): Rt[s, c_] = Vt[i, s]
    tot = mp.mpf(0); ab = mp.mpf(0)
    for U, d in zip(Us, dl):
        t = d * mp.det(mp.matrix([[Rt[u, c_] for c_ in range(kk)] for u in U]))
        for u in U: t *= x[u]
        tot += t; ab += abs(t)
    return float((-1) ** r * mp.sign(er) * abs(tot) / ab)


p = np.load(start)
for lam in lams:
    LOAD = lam; best = (val(p), p)
    for sig, sd in ((0.5, 1), (2.0, 2)):
        es = cma.CMAEvolutionStrategy(best[1], sig, {"verbose": -9, "maxfevals": int(os.environ.get("BUD", "1500")), "seed": sd})
        es.optimize(val)
        if es.result.fbest < best[0]: best = (es.result.fbest, es.result.xbest)
    p = best[1]
    print(f"{NETF} [mp {mp.mp.dps} digits, box e^±{BND:g}] lambda {lam:.4f}: min value {best[0]:+.5f} -> {'WRONG SIGN' if best[0] < 0 else 'stable'}", flush=True)
    np.save(f"followmp_{NETF}_{lam:.4f}.npy", p)
