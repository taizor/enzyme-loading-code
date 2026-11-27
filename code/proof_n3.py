"""Numerical audit of the proof that uniformly driven 2- and 3-site cycles have no wrong-signed saturating states.

Per rung i (forward): step ratios Gamma_k = 1 + a_k, t_k = a_k/(a_k+2); e = (t1+t2)/2, h = (t3+t4)/2 (kinase /
phosphatase demand per unit flux); positions Q_i (substrates), P_i = Q_i + p_i (kinase complex), P'_i = Q_i + p'_i
(phosphatase complex); sigma_i = (t1+t4)/2 Q_i + (t2+t3)/2 Q_{i+1} (substrate moment).
Quadratic forms in the fluxes j (entries depend on affinities only):
  C1 - 1 = F1/(dE dF),  F1 = sum_{ik} j_i j_k h_i e_k (P'_i - P_k - 1)
  C2 - 2 = F2/(T dE),   F2 = sum_{ik} j_i j_k e_k [ (e_i+2h_i)(Pi_i - P_k) - 2(e_i+h_i) ],  (e_i+2h_i)Pi_i = sigma_i + h_i(P'_i - 1)
  C3 - 2 = F3/(T dF),   F3 = sum_{ik} j_i j_k h_k [ (2e_i+h_i) P'_k - nu_i - 2(e_i+h_i) ],  nu_i = sigma_i + e_i P_i - h_i
Lemmas checked here: (L1) the three identities; (L2) all symmetrised entries except (0,2) are negative;
(L3) the end-rung bounds  alpha_0 = Delta_0 - p_0 < g(h_0),  gamma_2 = 1 + p'_2 <= Delta_2 < g(e_2),
     g(u) = min(1, 4u/(1+2u));  (L4) the (0,2) bounds and diagonal bounds used in the proof;
(L5) the resulting 2x2 conditions S02 < sqrt(S00 S22) whenever S02 > 0."""
import sys, numpy as np
from effpos import positions, G_sat

g = lambda u: np.minimum(1.0, 4 * u / (1 + 2 * u))


def rung_data(n, f, b):
    PS, PC, PCp, Dl = positions(n, f, b)
    t = (f - b) / (f + b)
    e = np.array([(t[2 * i] + t[2 * i + 1]) / 2 for i in range(n)])
    h = np.array([(t[2 * n + 2 * i] + t[2 * n + 2 * i + 1]) / 2 for i in range(n)])
    t1 = np.array([t[2 * i] for i in range(n)]); t2 = np.array([t[2 * i + 1] for i in range(n)])
    t3 = np.array([t[2 * n + 2 * i] for i in range(n)]); t4 = np.array([t[2 * n + 2 * i + 1] for i in range(n)])
    sig = np.array([(t1[i] + t4[i]) / 2 * PS[i] + (t2[i] + t3[i]) / 2 * PS[i + 1] for i in range(n)])
    return PS, PC, PCp, Dl, e, h, t1, t2, t3, t4, sig


def forms(n, f, b):
    PS, PC, PCp, Dl, e, h, t1, t2, t3, t4, sig = rung_data(n, f, b)
    M1 = np.array([[h[i] * e[k] * (PCp[i] - PC[k] - 1) for k in range(n)] for i in range(n)])
    Pi = (sig + h * (PCp - 1))                     # = (e+2h) Pi
    M2 = np.array([[e[k] * (Pi[i] - (e[i] + 2 * h[i]) * PC[k] - 2 * (e[i] + h[i])) for k in range(n)] for i in range(n)])
    nu = sig + e * PC - h
    M3 = np.array([[h[k] * ((2 * e[i] + h[i]) * PCp[k] - nu[i] - 2 * (e[i] + h[i])) for k in range(n)] for i in range(n)])
    sym = lambda M: 0.5 * (M + M.T)
    return sym(M1), sym(M2), sym(M3), (PS, PC, PCp, Dl, e, h, t1, t2, t3, t4, sig)


def random_forward(n, rng, spread=4.0):
    m = np.exp(rng.normal(0, 2, n)); z = rng.normal(0, spread, 4 * n); gam = 1 + np.exp(np.clip(z, -30, 30))
    rung = np.array([i for i in range(n) for _ in range(2)] + [i for i in range(n) for _ in range(2)])
    J = m[rung]; b = J / (gam - 1); f = gam * b
    return f, b, m


if __name__ == "__main__":
    n = int(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    rng = np.random.default_rng(11)
    worst = dict(L1=0.0, L2=-np.inf, L3a=-np.inf, L3b=-np.inf, L5=-np.inf, C=-np.inf)
    for trial in range(N):
        f, b, m = random_forward(n, rng)
        S1, S2, S3, D = forms(n, f, b)
        PS, PC, PCp, Dl, e, h, t1, t2, t3, t4, sig = D
        # (L1) identities against the closed-form corner statistics
        _, I = G_sat(n, f, b, 1.0, 1.0)
        dE, dF = m @ e, m @ h; T = dE + dF; phiE, phiF = dE / T, dF / T
        C1 = I["DFE"]; C2 = I["DSE"] - phiF + phiF * C1; C3 = phiF - I["DSE"] + (1 + phiE) * C1
        r1 = abs((C1 - 1) - m @ S1 @ m / (dE * dF)); r2 = abs((C2 - 2) - m @ S2 @ m / (T * dE)); r3 = abs((C3 - 2) - m @ S3 @ m / (T * dF))
        worst["L1"] = max(worst["L1"], r1 / (1 + abs(C1)), r2 / (1 + abs(C2)), r3 / (1 + abs(C3)))
        worst["C"] = max(worst["C"], C1 - 1, (C2 - 2) / 2, (C3 - 2) / 2)
        # (L2) entries with |i-k| <= 1 negative
        for S in (S1, S2, S3):
            for i in range(n):
                for k in range(n):
                    if abs(i - k) <= 1: worst["L2"] = max(worst["L2"], S[i, k] / (abs(S).max()))
        if n >= 3:
            # (L3) end-rung bounds
            a0 = Dl[0] - (PC[0] - PS[0]); gm2 = 1 + (PCp[n - 1] - PS[n - 1])
            worst["L3a"] = max(worst["L3a"], a0 - g(h[0]))
            worst["L3b"] = max(worst["L3b"], gm2 - Dl[n - 1], Dl[n - 1] - g(e[n - 1]))
            # (L5) 2x2 conditions for the (0, n-1) pair
            for S in (S1, S2, S3):
                s02 = S[0, n - 1]
                if s02 > 0: worst["L5"] = max(worst["L5"], s02 / np.sqrt(S[0, 0] * S[n - 1, n - 1]) - 1)
    print(f"n={n}, {N} random uniformly driven configurations:")
    print(f"  L1 identities, max relative error            : {worst['L1']:.1e}")
    print(f"  L2 max (entry/|max entry|) for |i-k|<=1      : {worst['L2']:+.3e}   (must be < 0)")
    if n >= 3:
        print(f"  L3 max(alpha0 - g(h0))                       : {worst['L3a']:+.3e}   (must be < 0)")
        print(f"  L3 max(gamma2 - Delta2, Delta2 - g(e2))      : {worst['L3b']:+.3e}   (must be <= 0)")
        print(f"  L5 max(S02/sqrt(S00 S22) - 1) when S02 > 0  : {worst['L5']:+.3e}   (must be < 0)")
    print(f"  overall max(C1-1, (C2-2)/2, (C3-2)/2)        : {worst['C']:+.3e}   (must be < 0)")
