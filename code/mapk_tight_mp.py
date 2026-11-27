"""Re-find the adversarial rate sets for the slightly negative coefficients and recheck them in 50-digit arithmetic."""
import sys, os, numpy as np, cma, mpmath as mp
exec(open("mapk_tight_adv.py").read().split("for key in tight:")[0].replace('NET = sys.argv[1]', 'NET = "MAPK"'))
mp.mp.dps = 50
from verify_ratio import indep_cols
cols = indep_cols(crn.S.astype(float))
def coef_mp(p, key):
    J = crn.ker @ (np.clip(p[:k], -30, 30)); a = np.abs(J) + np.exp(np.clip(p[k:k + crn.R], -12, 12))
    fm = [mp.mpf(float((a[i] + J[i]) / 2)) for i in range(crn.R)]; bm = [mp.mpf(float((a[i] - J[i]) / 2)) for i in range(crn.R)]
    Kt = mp.matrix(crn.R, n)
    for i in range(crn.R):
        for s in range(n): Kt[i, s] = fm[i] * int(crn.nu_p[s, i]) - bm[i] * int(crn.nu_m[s, i])
    Nn = mp.matrix(crn.S.astype(int).tolist()) * Kt
    Um, Sm, Vm = mp.svd_r(Nn)
    order = sorted(range(n), key=lambda i: Sm[i])
    assert Sm[order[kk - 1]] < mp.mpf(10) ** (-30) * max(Sm), "null space not resolved"
    Rt = mp.matrix(n, kk)
    for c, i in enumerate(order[:kk]):
        for s in range(n): Rt[s, c] = Vm[i, s]
    def minor(U): return mp.det(mp.matrix([[Rt[s, c] for c in range(kk)] for s in U]))
    w = mp.fsum(dl[t] * minor(Us[t]) * m for t, m in contrib[key].items())
    wabs = mp.fsum(abs(dl[t] * minor(Us[t]) * m) for t, m in contrib[key].items())
    wall = mp.fsum(dl[t] * minor(Us[t]) for t in range(len(Us)))
    B = mp.matrix(n, len(cols))
    for s in range(n):
        for jj, cj in enumerate(cols): B[s, jj] = int(crn.S[s, cj])
    A = mp.inverse(B.T * B) * B.T * Nn * B
    sk = mp.sign(mp.det(A)) * mp.sign(wall) * (-1) ** r
    return sk * w / wabs
for key in tight[4:8]:
    best = (np.inf, None)
    for rs in range(3):
        es = cma.CMAEvolutionStrategy(np.random.default_rng(rs).normal(0, 1, k + crn.R), 2.0, {"maxfevals": 4000, "verbose": -9, "seed": rs + 1})
        while not es.stop():
            Z = es.ask(); es.tell(Z, [coef_of(z, key) for z in Z])
        if es.result.fbest < best[0]: best = (es.result.fbest, es.result.xbest)
    print(f"  float {best[0]:+.3e}   50-digit {mp.nstr(coef_mp(best[1], key), 6)}   {key}", flush=True)
