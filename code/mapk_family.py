"""Explicit wrong-sign family in the full 3-tier MAPK cascade with ONE phosphatase P shared by tiers 2 and 3
(KK and K dual cycles).  Same construction as family_check.py, tier 2 = upstream cycle (kinase KKKp from tier 1),
tier 3 = downstream cycle (kinase KKpp).  Tier 1 (E1/E2 single cycle) is set irreversible with KKKp abundant.
Prediction: a = n_down (n_up + 2) - 1 = 2*4 - 1 = 7, value (1 - 7 lam)/(1 + 7 lam)."""
import sys, itertools, numpy as np, mpmath as mp
from famlaws import build_ext, family_laws
from scipy.linalg import null_space


def mapk_family(lam, s, dps=120):
    mp.mp.dps = dps
    conv = [("E1", "KKK", "KKKp"), ("E2", "KKKp", "KKK"),
            ("KKKp", "KK", "KKp"), ("KKKp", "KKp", "KKpp"), ("P", "KKpp", "KKp"), ("P", "KKp", "KK"),
            ("KKpp", "K", "Kp"), ("KKpp", "Kp", "Kpp"), ("P", "Kpp", "Kp"), ("P", "Kp", "K")]
    crn, sp = build_ext(conv); L, _, _ = family_laws(crn)
    n, R = crn.Sp, crn.R; kk = L.shape[0]; r = np.linalg.matrix_rank(crn.S)
    e = lambda c: mp.e ** (mp.mpf(c) * s)
    J = [mp.mpf(1)] * R; ratio = [e(-1)] * R
    for c, (E, S, P) in enumerate(conv):
        if E == "P" and S == "KKp" and P == "KK": ratio[2 * c + 1] = e(1)      # release P:KKp -> KK + P at equilibrium
    a = [J[q] * (1 + ratio[q]) for q in range(R)]
    f = [(a[q] + J[q]) / 2 for q in range(R)]; b = [(a[q] - J[q]) / 2 for q in range(R)]
    x = {q: e(-1) for q in sp}
    x["P:KKp"] = e(-0.27); x["K"] = e(1); x["Kpp"] = e(0); x["P:Kpp"] = e(0.37)
    x["KKK"] = e(-1)
    extra = {"E1": e(0), "E2": e(0), "KKKp": e(0.8), "P": e(-1), "KKpp": e(-0.9)}
    for E in extra:
        x[E] = sum(x[q] for q in sp if q.startswith(E + ":")) / lam + extra[E]
    X = [x[q] for q in sp]
    N = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            N[i, j] = sum(crn.S[i, q] * (f[q] * crn.nu_p[j, q] - b[q] * crn.nu_m[j, q]) for q in range(R) if crn.S[i, q] != 0)
    V = mp.matrix(null_space(L).tolist()); M = N.copy()
    for j in range(n):
        for i in range(n): M[i, j] = N[i, j] / X[j]
    er = mp.det(V.T * M * V)
    U_, Sv, Vt = mp.svd_r(N); order = sorted(range(n), key=lambda i: Sv[i])[:kk]
    Rt = mp.matrix(n, kk)
    for cc, i in enumerate(order):
        for q in range(n): Rt[q, cc] = Vt[i, q]
    tot = mp.mpf(0); ab = mp.mpf(0)
    for U in itertools.combinations(range(n), kk):
        d = np.linalg.det(L[:, list(U)])
        if abs(d) < 1e-9: continue
        t = int(round(d)) * mp.det(mp.matrix([[Rt[u, cc] for cc in range(kk)] for u in U]))
        for u in U: t *= X[u]
        tot += t; ab += abs(t)
    load = {E: float(sum(x[q] for q in sp if q.startswith(E + ":")) / x[E]) for E in extra}
    return float((-1) ** r * mp.sign(er) * abs(tot) / ab), int((-1) ** r * mp.sign(er)), load


if __name__ == "__main__":
    for lam in (0.5, 0.2, 0.15, 0.13):
        for s in (20, 40):
            v, sg, load = mapk_family(lam, s)
            print(f"MAPK P2=P3, lam={lam}, s={s}: value {v:+.6f}  (formula a=7: {(1-7*lam)/(1+7*lam):+.6f}); "
                  f"e_r sign {'stable' if sg > 0 else 'WRONG'}; loadings {{{', '.join(f'{k}: {v_:.3g}' for k, v_ in load.items())}}}", flush=True)
