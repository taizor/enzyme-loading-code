"""Explicit kernel (effective positions) for kinase sharing KS(n_up, n_down), derived from the route equations.
Per conversion route r (enzyme E, S -> Q, complex C; reactions E+S <-> C <-> E+Q with forward/backward fluxes f1,b1,f2,b2,
J = f1-b1 = f2-b2, sigma = f1+b2 = f2+b1):  c_hat = y_S + (b2/sigma)(y_Q - y_S),  phi = f1 f2/sigma, beta = b1 b2/sigma.
Rung with kinase routes r (fluxes J_r) and phosphatase route P:  Delta = sum_r J_r d_r / (sum_r phi_r + beta_P).
Rows (basis theta, d1, d2, uA, uB):  z_K = e_theta, z_F1 = e_theta - e_d1, z_F2 = e_theta - e_d2,
  A: forms -z_K + uA + a d1, K:A u_A + c d1, F1:A u_A + (c - 1) d1          (d1 = e_d1; kappa = a_top)
  z_At = row of the top form A_nu;  d_K = e_d2, d_A = z_At - z_F2
  B: forms -z_K + uB + x d_K + x' d_A;   E:B  z_E - z_K + uB + c_hat (2-dim, along d_K, d_A).
Check: residual of S K~ Theta (should be ~1e-15) and rank 5.  Usage: ks_pos2.py nu nd"""
import sys, numpy as np
from ks_pos import network, rates
from famlaws import build_ext
def positions(conv, nu, nd, f, b):
    """returns dicts: form position (tier, k) -> vector in its own coords; complex (enz, tier, k) -> c_hat"""
    R = len(conv)
    def route(c):
        f1, b1, f2, b2 = f[2 * c], b[2 * c], f[2 * c + 1], b[2 * c + 1]
        s = f1 + b2; return f1 - b1, f1 * f2 / s, b1 * b2 / s, b2 / s
    out = {}
    # tier A: routes K (conv i), F1 (conv nu + i)
    a = [np.zeros(1)]
    for i in range(nu):
        JK, phK, beK, wK = route(i); JP, phP, beP, wP = route(nu + i)
        D = np.array([JK / (phK + beP)]); a.append(a[-1] + D)
        out[("K", "A", i)] = a[i] + wK * (a[i + 1] - a[i]); out[("F1", "A", i + 1)] = a[i + 1] + wP * (a[i] - a[i + 1])
    o = 2 * nu; y = [np.zeros(2)]
    for k in range(nd):
        JA, phA, beA, wA = route(o + k); JK, phK, beK, wK = route(o + nd + k); JP, phP, beP, wP = route(o + 2 * nd + k)
        D = np.array([JK, JA]) / (phK + phA + beP); y.append(y[-1] + D)
        out[("K", "B", k)] = y[k] + wK * (y[k + 1] - y[k]); out[("At", "B", k)] = y[k] + wA * (y[k + 1] - y[k])
        out[("F2", "B", k + 1)] = y[k + 1] + wP * (y[k] - y[k + 1])
    return a, y, out
def theta(nu, nd, sp, a, y, cp):
    e = np.eye(5); th, d1, d2, uA, uB = e
    zK, zF1, zF2 = th, th - d1, th - d2
    R = {"K": zK, "F1": zF1, "F2": zF2}
    for i in range(nu + 1): R[f"A{i}"] = -zK + uA + a[i][0] * d1
    zAt = R[f"A{nu}"]; dK, dA = d2, zAt - zF2
    for k in range(nd + 1): R[f"B{k}"] = -zK + uB + y[k][0] * dK + y[k][1] * dA
    for i in range(nu): R[f"K:A{i}"] = uA + cp[("K", "A", i)][0] * d1; R[f"F1:A{i+1}"] = uA + (cp[("F1", "A", i + 1)][0] - 1) * d1
    zE = {"K": zK, "At": zAt, "F2": zF2}
    for k in range(nd):
        R[f"K:B{k}"] = zE["K"] - zK + uB + cp[("K", "B", k)] @ np.array([dK, dA])
        R[f"A{nu}:B{k}"] = zE["At"] - zK + uB + cp[("At", "B", k)] @ np.array([dK, dA])
        R[f"F2:B{k+1}"] = zE["F2"] - zK + uB + cp[("F2", "B", k + 1)] @ np.array([dK, dA])
    return np.array([R[s] for s in sp])
if __name__ == "__main__":
    nu, nd = int(sys.argv[1]), int(sys.argv[2]); conv, A, B = network(nu, nd)
    crn, sp = build_ext(conv); S = crn.nu_m - crn.nu_p; rng = np.random.default_rng(5); worst = 0; ranks = set()
    for t in range(200):
        f, b = rates(conv, nu, nd, rng)
        a, y, cp = positions(conv, nu, nd, f, b); Th = theta(nu, nd, sp, a, y, cp)
        Kt = f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T
        worst = max(worst, np.abs(S @ Kt @ Th).max() / np.abs(S @ Kt).max()); ranks.add(np.linalg.matrix_rank(Th))
    print(f"KS({nu},{nd}): kernel residual of the explicit positions {worst:.1e}, rank {ranks}")
