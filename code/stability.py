"""Can a saturating state always be chosen linearly stable?
Admissible family: x_s = d_s / l_s on supp(d) with l in span(L), sign(l_s) = sign(d_s);
for d_s = 0: l_s = 0 and x_s free (or limit x_s -> 0).
Jacobian on the compatibility class: A(x) = Q^T S Ktil diag(1/x) Q,  Ktil = f nu+^T - b nu-^T (fixed by fluxes)."""
import sys, json
import numpy as np
from scipy.optimize import minimize, linprog
from crn import CRN, random_crn
from crn_partial import hidden_thomson, precision_X


def admissible_param(crn, d, tol=1e-10):
    """Return a parametrisation mu -> l = L^T mu restricted to l_s = 0 on zero-demand species,
    plus a feasibility LP check of sign(l_s) = sign(d_s) on supp(d)."""
    nz = np.abs(d) > tol
    Lt = crn.L.T                                  # Sp x k
    # impose l_s = 0 on zero-demand species: mu in null space of Lt[~nz]
    if (~nz).any():
        from scipy.linalg import null_space
        Nm = null_space(Lt[~nz]) if Lt[~nz].size else np.eye(Lt.shape[1])
    else:
        Nm = np.eye(Lt.shape[1])
    B = Lt @ Nm                                   # l = B nu
    if B.shape[1] == 0:
        return None, nz
    A_ub = -(np.sign(d[nz])[:, None] * B[nz]); b_ub = -np.abs(d[nz]) / np.abs(d[nz]).max()
    res = linprog(np.zeros(B.shape[1]), A_ub=A_ub, b_ub=b_ub, bounds=[(None, None)] * B.shape[1], method="highs")
    if res.status != 0:
        return None, nz
    return (B, res.x), nz


def max_re(crn, J, a, x):
    f, b = (a + J) / 2, (a - J) / 2
    K = (f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T) / x[None, :]
    A = crn.Q.T @ crn.S @ K @ crn.Q
    return float(np.max(np.linalg.eigvals(A).real)) / np.abs(A).max()


def stabilise(crn, J, a, d, param, nz, rng, starts=20):
    B, nu0 = param
    sgn = np.sign(d)
    best = (np.inf, None)
    for s in range(starts):
        nu = nu0 * (1 + 0.5 * rng.normal(size=nu0.shape)) if s else nu0.copy()
        z = rng.normal(0, 1.5, (~nz).sum())
        def unpack(p):
            nuv = p[:len(nu0)]; zz = p[len(nu0):]
            l = B @ nuv
            if np.any(l[nz] * sgn[nz] <= 1e-9):
                return None
            x = np.empty(crn.Sp); x[nz] = d[nz] / l[nz]; x[~nz] = np.exp(np.clip(zz, -10, 10))
            return x
        def obj(p):
            x = unpack(p)
            return 10.0 if x is None else max_re(crn, J, a, x)
        r = minimize(obj, np.r_[nu, z], method="Nelder-Mead", options=dict(maxiter=4000, fatol=1e-12, xatol=1e-10))
        if r.fun < best[0]:
            best = (r.fun, unpack(r.x))
    return best


if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    tally = {"stable at first choice": 0, "rescued by l / free x": 0, "unrescued": 0}
    checks = []; unres = []
    ntried = 0
    while sum(tally.values()) < 400 and ntried < 300000:
        ntried += 1
        Sp = int(rng.integers(3, 6)); R = int(rng.integers(Sp, Sp + 3))
        crn = random_crn(rng, Sp, R, open_prob=0.0)
        if crn is None or crn.L.shape[0] < 1:
            continue
        J = crn.ker @ rng.normal(0, 1, crn.ker.shape[1]); J[np.abs(J) < 1e-10] = 0
        a = np.abs(J) + np.exp(rng.normal(0, 1, crn.R))
        X = rng.random(crn.R) < 0.5
        if X.sum() == 0 or np.all(J[X] == 0):
            continue
        v, RY, Pi, d = hidden_thomson(crn, J, a, X)
        param, nz = admissible_param(crn, d)
        if param is None:
            continue
        B, nu0 = param
        l = B @ nu0
        x0 = np.ones(crn.Sp); x0[nz] = d[nz] / l[nz]
        m0 = max_re(crn, J, a, x0)
        if m0 < -1e-6:
            tally["stable at first choice"] += 1
            xs = x0
        else:
            m, xs = stabilise(crn, J, a, d, param, nz, rng)
            if m < -1e-6:
                tally["rescued by l / free x"] += 1
            else:
                tally["unrescued"] += 1
                unres.append(dict(nu_p=crn.nu_p.tolist(), nu_m=crn.nu_m.tolist(), J=J.tolist(), a=a.tolist(),
                                  X=X.tolist(), d=d.tolist(), best=m))
                continue
        P = precision_X(crn, J, a, xs, X)
        if np.isfinite(P):
            checks.append(P / Pi)
    print(tally)
    c = np.array(checks)
    print(f"P_X/Pi_X at the stable saturating state: n={len(c)} min={c.min():.8f} max={c.max():.8f}")
    json.dump(unres, open(f"unrescued_{sys.argv[1] if len(sys.argv) > 1 else 0}.json", "w"))


def max_re_med(crn, J, a, x):
    """Growth rate of the leading mode relative to the MEDIAN eigenvalue modulus on the class
    (insensitive to stiff fast modes, unlike max_re which divides by the largest matrix entry)."""
    f, b = (a + J) / 2, (a - J) / 2
    K = (f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T) / x[None, :]
    A = crn.Q.T @ crn.S @ K @ crn.Q
    ev = np.linalg.eigvals(A)
    med = np.median(np.abs(ev))
    return float(np.max(ev.real)) / med if med > 0 else float("nan")
