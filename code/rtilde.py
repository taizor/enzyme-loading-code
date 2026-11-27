"""Explicit right null space Rt of N = S Ktil for the reversible n-site futile cycle (rung recursion), and the
3x3 criterion: core determinant has the stable sign  <=>  det(L X Rt) > 0  (basis (rho_E, rho_F, rho_S0),
rows (E-law, F-law, S-law)); validated for n = 2, 3, 4 on random reversible states of all flux signs."""
import numpy as np


def rtilde(n, f, b, species, xp=np):
    """f, b: per-reaction forward/backward rates in futile(n) build order. Returns Rt (n_species x 3)."""
    ix = {s: i for i, s in enumerate(species)}
    cols = []
    for basis in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        rE, rF, rS = basis
        rho = [0] * len(species)
        rho[ix["E"]] = rE; rho[ix["F"]] = rF; rho[ix["S0"]] = rS
        for i in range(n):
            e1, e2 = 2 * i, 2 * i + 1                  # E-step i: bind, release
            g1, g2 = 2 * n + 2 * i, 2 * n + 2 * i + 1  # F-step i (S_{i+1} -> S_i): bind, release
            Pp, Pm, eps = f[e1] * f[e2], b[e1] * b[e2], f[e2] + b[e1]
            Qp, Qm, epsp = f[g1] * f[g2], b[g1] * b[g2], f[g2] + b[g1]
            rSi = rho[ix[f"S{i}"]]
            rSn = (Qm * (rSi + rF) - Qp * rF + (epsp / eps) * (Pp * (rSi + rE) - Pm * rE)) / (Qp + (epsp / eps) * Pm)
            w = (Pp * (rSi + rE) - Pm * (rSn + rE)) / eps
            rho[ix[f"S{i+1}"]] = rSn
            rho[ix[f"E:S{i}"]] = (w + b[e2] * (rSn + rE)) / f[e2]
            rho[ix[f"F:S{i+1}"]] = (w + b[g2] * (rSi + rF)) / f[g2]
        cols.append(rho)
    return cols


if __name__ == "__main__":
    import sys
    from enzymatic import build
    from poscheck import futile
    from famlaws import family_laws
    n = int(sys.argv[1])
    conv, rung_of_conv = futile(n); crn, species = build(conv)
    L, rL, kL = family_laws(crn)
    r = np.linalg.matrix_rank(crn.S)
    # order laws as (E, F, S)
    def lawkey(l):
        names = [species[i] for i in range(len(species)) if l[i]]
        return 0 if "E" in names else (1 if "F" in names else 2)
    L = np.array(sorted(L, key=lawkey))
    rung = []
    for c in rung_of_conv: rung += [c, c]
    rng = np.random.default_rng(0); agree = 0; tot = 0
    for t in range(3000):
        sg = rng.choice([-1, 1], n); m = np.exp(rng.normal(0, 1, n))
        J = (sg * m)[rung]; a = np.abs(J) + np.exp(rng.normal(0, 2, crn.R)); f, b = (a + J) / 2, (a - J) / 2
        x = np.exp(rng.normal(0, 2, crn.Sp))
        Rt = np.array(rtilde(n, f, b, species)).T
        Kt = f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T
        assert np.abs(crn.S @ Kt @ Rt).max() < 1e-8 * np.abs(crn.S @ Kt).max() * np.abs(Rt).max(), "not a null vector"
        A = crn.Q.T @ crn.S @ (Kt / x[None, :]) @ crn.Q
        s_core, _ = np.linalg.slogdet(A)
        stable_sign = s_core * (-1) ** r > 0
        d3 = np.linalg.det(L @ np.diag(x) @ Rt)
        tot += 1; agree += (stable_sign == (d3 > 0))
    print(f"n={n}: criterion 'det(L X Rt) > 0 <=> core det has stable sign' agrees on {agree}/{tot} random reversible states")
