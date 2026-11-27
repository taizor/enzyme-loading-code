"""Explicit counterexample family for a phosphatase P shared by an n_up-site upstream cycle (kinase E1) and an
n_down-site downstream cycle driven by K = A_{n_up}.  No optimisation: everything is set by the regime pattern
(all reactions irreversible except P:A1 -> A0 + P at equilibrium; all rung fluxes = 1) and a scale pattern with
parameter s (x ~ e^{c s}).  Steady states are exact by construction (rate constants are defined from (J, a, x)).
Prints the calibrated determinant value and compares with (1 - a lam)/(1 + a lam), a = n_down (n_up + 2) - 1."""
import sys, itertools, numpy as np, mpmath as mp
from famlaws import build_ext, family_laws
from scipy.linalg import null_space


def family(nu, nd, lam, s, dps=80, terms_out=None):
    mp.mp.dps = dps
    conv = [("E1", f"A{i}", f"A{i+1}") for i in range(nu)] + [("P", f"A{i+1}", f"A{i}") for i in range(nu)]
    K = f"A{nu}"
    conv += [(K, f"B{j}", f"B{j+1}") for j in range(nd)] + [("P", f"B{j+1}", f"B{j}") for j in range(nd)]
    crn, sp = build_ext(conv); L, _, _ = family_laws(crn); ix = {q: i for i, q in enumerate(sp)}
    n, R = crn.Sp, crn.R; kk = L.shape[0]; r = np.linalg.matrix_rank(crn.S)
    e = lambda c: mp.e ** (mp.mpf(c) * s)
    # fluxes: every conversion carries flux 1 in its written direction
    J = [mp.mpf(1)] * R
    ratio = [e(-1)] * R                                  # irreversible: a/|J| - 1 = e^{-s}
    for c, (E, S, P) in enumerate(conv):
        if E == "P" and S == "A1" and P == "A0": ratio[2 * c + 1] = e(1)   # P:A1 -> A0 + P at equilibrium
    a = [J[q] * (1 + ratio[q]) for q in range(R)]
    f = [(a[q] + J[q]) / 2 for q in range(R)]; b = [(a[q] - J[q]) / 2 for q in range(R)]
    # scale pattern (exponents in units of s)
    x = {q: e(-1) for q in sp}
    x["P:A1"] = e(-0.27); x[f"B0"] = e(1); x[f"B{nd}"] = e(0)
    x[f"P:B{nd}"] = e(0.37)
    enz = {"E1": None, "P": None, K: None}
    for E in enz:
        cp = [q for q in sp if q.startswith(E + ":")]
        bound = sum(x[q] for q in cp)
        extra = {"E1": e(0.8), "P": e(-1), K: e(-0.9)}[E]
        x[E] = bound / lam + extra
    X = [x[q] for q in sp]
    N = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            N[i, j] = sum(crn.S[i, q] * (f[q] * crn.nu_p[j, q] - b[q] * crn.nu_m[j, q]) for q in range(R) if crn.S[i, q] != 0)
    U_, Sv, Vt = mp.svd_r(N); order = sorted(range(n), key=lambda i: Sv[i])[:kk]
    Rt = mp.matrix(n, kk)
    for cc, i in enumerate(order):
        for q in range(n): Rt[q, cc] = Vt[i, q]
    V = mp.matrix(null_space(L).tolist()); M = N.copy()
    for j in range(n):
        for i in range(n): M[i, j] = N[i, j] / X[j]
    er = mp.det(V.T * M * V)
    tot = mp.mpf(0); ab = mp.mpf(0)
    for U in itertools.combinations(range(n), kk):
        d = np.linalg.det(L[:, list(U)])
        if abs(d) < 1e-9: continue
        t = int(round(d)) * mp.det(mp.matrix([[Rt[u, cc] for cc in range(kk)] for u in U]))
        for u in U: t *= X[u]
        tot += t; ab += abs(t)
        if terms_out is not None: terms_out.append((tuple(sp[u] for u in U), t))
    return float((-1) ** r * mp.sign(er) * abs(tot) / ab), n


if __name__ == "__main__":
    lam = float(sys.argv[1]) if len(sys.argv) > 1 else 0.5
    for nu, nd in [(1, 1), (2, 1), (1, 2), (2, 2), (1, 3), (2, 3), (3, 1), (3, 2), (1, 4)]:
        a = nd * (nu + 2) - 1
        for s in (20, 40):
            v, n = family(nu, nd, lam, s)
            print(f"(n_up,n_down)=({nu},{nd}) species {n:2d}  s={s}: value {v:+.6f}   formula (1-a*lam)/(1+a*lam), a={a}: {(1-a*lam)/(1+a*lam):+.6f}", flush=True)
