"""Effective-position ('rate-weighted moment') criterion for the reversible n-site futile cycle.

Null vectors of N = S K~ (K~ = F nu+^T - B nu-^T) in the basis (theta_E, delta, u0):
for every reaction r of rung i:  f_r phi(source) - b_r phi(target) = w_i  =>  deviations psi = phi - u_i
are multiplied by f/b across each reaction.  With Gamma_1..4 = f/b of (E-bind, E-release, F-bind, F-release),
Gamma_E = Gamma_1 Gamma_2, Gamma_F = Gamma_3 Gamma_4,  c_i = (Gamma_F - 1)/(Gamma_E Gamma_F - 1):
   P(S_{i+1}) = P(S_i) + Delta_i,   1/Delta_i = 1 + 1/(Gamma_E - 1) + 1/(Gamma_F - 1)
   P(C_i)  = P(S_i) - c_i + Gamma_1 c_i
   P(C'_i) = P(S_i) - c_i - Gamma_3 (Gamma_E - 1)/(Gamma_E Gamma_F - 1)
The stoichiometric-class determinant has the stable sign  <=>  det(Mt) < 0  with the MOMENT MATRIX
   | x_E    m_E              X_E           |     X_E = sum_i [C_i],   m_E = sum_i [C_i]  P(C_i)
   | x_F    m_F - x_F        X_F           |     X_F = sum_i [C'_i],  m_F = sum_i [C'_i] P(C'_i)
   | -X_S   m_S + m_E + m_F  X_S+X_E+X_F   |     X_S = sum_k [S_k],   m_S = sum_k [S_k]  P(S_k)
(irreversible limit: P = site index).  Positions are defined up to a common shift."""
import numpy as np


def positions(n, f, b):
    """f, b: forward/backward rates in futile(n) order (E-steps bind/release, then F-steps bind/release)."""
    PS = np.zeros(n + 1); PC = np.zeros(n); PCp = np.zeros(n); Delta = np.zeros(n)
    for i in range(n):
        e1, e2, g1, g2 = 2 * i, 2 * i + 1, 2 * n + 2 * i, 2 * n + 2 * i + 1
        G1, G2, G3, G4 = f[e1] / b[e1], f[e2] / b[e2], f[g1] / b[g1], f[g2] / b[g2]
        GE, GF = G1 * G2, G3 * G4
        den = GE * GF - 1.0
        c = (GF - 1.0) / den
        mu = PS[i] - c
        PS[i + 1] = mu + GE * c
        PC[i] = mu + G1 * c
        PCp[i] = mu - G3 * (GE - 1.0) / den
        Delta[i] = PS[i + 1] - PS[i]
    return PS, PC, PCp, Delta


def moment_matrix(n, x, PS, PC, PCp, species):
    ix = {s: i for i, s in enumerate(species)}
    xE, xF = x[ix["E"]], x[ix["F"]]
    C = np.array([x[ix[f"E:S{i}"]] for i in range(n)]); Cp = np.array([x[ix[f"F:S{i+1}"]] for i in range(n)])
    S = np.array([x[ix[f"S{k}"]] for k in range(n + 1)])
    XE, XF, XS = C.sum(), Cp.sum(), S.sum()
    mE, mF, mS = C @ PC, Cp @ PCp, S @ PS
    return np.array([[xE, mE, XE], [xF, mF - xF, XF], [-XS, mS + mE + mF, XS + XE + XF]])


def G_sat(n, f, b, alpha, beta, gamma=1.0):
    """Saturating-state discriminant: det(Mt) * alpha beta gamma / (d_E d_F)  (stable <=> G < 0)."""
    J = f - b; a = f + b; q = J ** 2 / a
    dC = np.array([0.5 * (q[2 * i] + q[2 * i + 1]) for i in range(n)])
    dCp = np.array([0.5 * (q[2 * n + 2 * i] + q[2 * n + 2 * i + 1]) for i in range(n)])
    dS = np.zeros(n + 1)
    for i in range(n):
        dS[i] += 0.5 * (q[2 * i] + q[2 * n + 2 * i + 1]); dS[i + 1] += 0.5 * (q[2 * i + 1] + q[2 * n + 2 * i])
    PS, PC, PCp, _ = positions(n, f, b)
    dE, dF = dC.sum(), dCp.sum(); T = dE + dF
    PE, PF, PSm = dC @ PC / dE, dCp @ PCp / dF, dS @ PS / dS.sum()
    rE, rF = alpha / (alpha + gamma), beta / (beta + gamma)
    DFE, DSE = PF - PE, PSm - PE
    G = -2 * T + (rE - rF) * (T * DSE - dF) + DFE * (rF * T * (1 + rE) + (1 - rE) * rF * dE + rE * (1 - rF) * dF)
    return G / T, dict(PE=PE, PF=PF, PS=PSm, dE=dE, dF=dF, rE=rE, rF=rF, DFE=DFE, DSE=DSE)


if __name__ == "__main__":
    import sys
    from enzymatic import build
    from poscheck import futile
    from famlaws import demand
    n = int(sys.argv[1])
    conv, rung_of_conv = futile(n); crn, species = build(conv)
    rung = []
    for c in rung_of_conv: rung += [c, c]
    r = np.linalg.matrix_rank(crn.S)
    rng = np.random.default_rng(1); ok1 = ok2 = tot = 0; maxrel = 0.0
    for t in range(4000):
        sg = rng.choice([-1, 1], n); m = np.exp(rng.normal(0, 1, n))
        J = (sg * m)[rung]; a = np.abs(J) + np.exp(rng.normal(0, 2, crn.R)); f, b = (a + J) / 2, (a - J) / 2
        Kt = f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T
        PS, PC, PCp, _ = positions(n, f, b)
        # (1) generic state
        x = np.exp(rng.normal(0, 2, crn.Sp))
        s_core, _ = np.linalg.slogdet(crn.Q.T @ crn.S @ (Kt / x[None, :]) @ crn.Q)
        stable = s_core * (-1) ** r > 0
        ok1 += (stable == (np.linalg.det(moment_matrix(n, x, PS, PC, PCp, species)) < 0))
        # (2) saturating state and the closed-form discriminant
        al, be = np.exp(rng.normal(0, 2, 2))
        ell = np.array([al if s == "E" else be if s == "F" else al + 1 if s.startswith("E:") else be + 1 if s.startswith("F:") else 1.0 for s in species])
        xs = demand(crn, J, a) / ell
        dm = np.linalg.det(moment_matrix(n, xs, PS, PC, PCp, species))
        Gn, info = G_sat(n, f, b, al, be)
        pred = Gn * (info["dE"] + info["dF"]) * info["dE"] * info["dF"] / (al * be)
        maxrel = max(maxrel, abs(dm - pred) / max(abs(dm), 1e-300))
        s_core2, _ = np.linalg.slogdet(crn.Q.T @ crn.S @ (Kt / xs[None, :]) @ crn.Q)
        ok2 += ((s_core2 * (-1) ** r > 0) == (Gn < 0))
        tot += 1
    print(f"n={n}: generic-state criterion {ok1}/{tot};  saturating closed form G vs exact sign {ok2}/{tot};  "
          f"max rel. deviation det(Mt) vs G-formula {maxrel:.1e}")
