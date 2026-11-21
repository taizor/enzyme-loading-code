"""Unified 'demand-supply' theorem for CRNs with partial observation (LNA regime).
Observed reactions X, hidden Y.
  Bound:  P_X <= Pi_X = sum_X J^2/a + R_Y,   R_Y = min sum_Y v^2/a  s.t.  S_Y v_Y = -S_X J_X
  Optimal hidden flow v*_Y = a_Y S_Y^T psi (potential form).
  Demand  d_s = 1/2 sum_rho (v_rho J_rho / a_rho) (nu+ + nu-)_{s rho}   (v = J on X, v* on Y)
  Equality at concentrations x  <=>  d / x in span(conservation laws)
     => attainable iff exists l in span(L) with sign(l_s) = sign(d_s) wherever d_s != 0; then x_s = d_s / l_s.
"""
import sys
import numpy as np
from scipy.linalg import null_space
from scipy.optimize import linprog, minimize
from crn import CRN, random_crn


def hidden_thomson(crn, J, a, X):
    Y = ~X
    SY = crn.S[:, Y]; c = -crn.S[:, X] @ J[X]
    L = SY @ (a[Y][:, None] * SY.T)
    psi = np.linalg.lstsq(L, c, rcond=None)[0]
    vY = a[Y] * (SY.T @ psi)
    assert np.allclose(SY @ vY, c, atol=1e-8)
    v = J.copy(); v[Y] = vY
    RY = float(np.sum(vY ** 2 / a[Y]))
    Pi = float(np.sum(J[X] ** 2 / a[X]) + RY)
    d = 0.5 * ((crn.nu_p + crn.nu_m) * (v * J / a)[None, :]).sum(1)
    return v, RY, Pi, d


def sign_matched_law(crn, d, tol=1e-10):
    """LP: find l in span(L) with l_s d_s >= |d_s| (sign match with margin, scale-free) for d_s != 0."""
    if crn.L.shape[0] == 0:
        return None
    nz = np.abs(d) > tol
    k = crn.L.shape[0]
    A_ub = -(np.sign(d[nz])[:, None] * crn.L.T[nz]); b_ub = -np.abs(d[nz]) / np.abs(d[nz]).max()
    res = linprog(np.zeros(k), A_ub=A_ub, b_ub=b_ub, bounds=[(None, None)] * k, method="highs")
    return None if res.status != 0 else crn.L.T @ res.x


def precision_X(crn, J, a, x, X):
    st = crn.stats(J, a, x)
    if not st["stable"]:
        return np.nan
    Q = crn.Q; K = st["K"]
    A = Q.T @ crn.S @ K @ Q
    ev = np.linalg.eigvals(A)
    scale = np.abs(K).max() * np.abs(crn.S).max()
    if np.max(ev.real) > -1e-6 * scale or np.linalg.cond(A) > 1e10:
        return np.nan                                   # too close to instability: LNA unreliable
    C = st["C"][np.ix_(X, X)]; JX = J[X]
    lam, U = np.linalg.eigh(0.5 * (C + C.T))
    keep = lam > 1e-9 * lam.max()
    g = U[:, keep].T @ JX
    if np.linalg.norm(JX - U[:, keep] @ g) > 1e-8 * np.linalg.norm(JX):
        return np.nan                                   # mean current in a zero-variance direction: degenerate
    return float(np.sum(g ** 2 / lam[keep]))


if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    out = {"neg-demand attainable": [], "nonneg-demand attainable": [], "not attainable": []}
    unstable = 0; viol = 0; ntried = 0
    while len(out["neg-demand attainable"]) < 15 and ntried < 200000:
        ntried += 1
        Sp = int(rng.integers(3, 6)); R = int(rng.integers(Sp, Sp + 3))
        crn = random_crn(rng, Sp, R, open_prob=0.0)
        if crn is None or crn.L.shape[0] < 2:
            continue
        J = crn.ker @ rng.normal(0, 1, crn.ker.shape[1]); J[np.abs(J) < 1e-10] = 0
        a = np.abs(J) + np.exp(rng.normal(0, 1, crn.R))
        X = rng.random(crn.R) < 0.5
        if X.sum() == 0 or X.all() or np.all(J[X] == 0):
            continue
        v, RY, Pi, d = hidden_thomson(crn, J, a, X)
        # bound check at random concentrations
        for _ in range(5):
            P = precision_X(crn, J, a, np.exp(rng.normal(0, 1.5, crn.Sp)), X)
            if np.isfinite(P) and P > Pi * (1 + 1e-7):
                viol += 1
        l = sign_matched_law(crn, d)
        if l is not None:
            x = np.where(np.abs(d) > 1e-10, d / np.where(np.abs(l) > 1e-14, l, 1), 1e-7)
            P = precision_X(crn, J, a, x, X)
            if not np.isfinite(P):
                unstable += 1; continue
            key = "neg-demand attainable" if np.any(d < -1e-10) else "nonneg-demand attainable"
            out[key].append(P / Pi)
        elif len(out["not attainable"]) >= 40:
            continue
        else:
            best = 0.0
            for s in range(10):
                f = lambda z: (lambda P: 1.0 if not np.isfinite(P) else -P / Pi)(precision_X(crn, J, a, np.exp(np.clip(z, -12, 12)), X))
                r = minimize(f, rng.normal(0, 1.5, crn.Sp), method="Nelder-Mead", options=dict(maxiter=3000, fatol=1e-13, xatol=1e-10))
                best = max(best, -r.fun)
            if len(out["not attainable"]) < 40: out["not attainable"].append(best)
    print(f"bound violations: {viol};  unstable at predicted x*: {unstable}")
    for k, vals in out.items():
        vals = np.array(vals)
        if len(vals):
            print(f"{k:26s}: n={len(vals):3d}  P_X/Pi_X  min={vals.min():.8f}  median={np.median(vals):.8f}  max={vals.max():.8f}")
        else:
            print(f"{k:26s}: none")
