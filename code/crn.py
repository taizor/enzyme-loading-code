"""Mass-action CRNs in the linear-noise (large-volume) regime.

Species s, reactions rho with reactant stoichiometry nu_p (Sp x R) and product stoichiometry nu_m.
S = nu_m - nu_p.  Fluxes f (forward), b (backward), J = f - b, a = f + b, q = J^2/a.
Concentrations x are free once fluxes are fixed (rate constants absorb them).
K_{rho s} = dJ_rho/dx_s = (f nu_p - b nu_m)/x.
Long-time covariance of net reaction counts (per volume):  C = M diag(a) M^T,
  M = I - K Q (Q^T S K Q)^{-1} Q^T S,   Q = orthonormal basis of im S.
Optimal precision P = max_d (d.J)^2/(d^T C d) = max over e in range(M^T) of (e.J)^2/(e^T diag(a) e).
Saturation (P = sum q) <=> K^T t in rowspan(L) (L = conservation laws), t = J/a,
  and (K^T t)_s = sum_rho q_rho (nu_p + nu_m)_{s rho} / (2 x_s).
"""
import numpy as np
from scipy.linalg import null_space, orth
from scipy.optimize import linprog, minimize


class CRN:
    def __init__(self, nu_p, nu_m):
        self.nu_p = np.asarray(nu_p, float); self.nu_m = np.asarray(nu_m, float)
        self.S = self.nu_m - self.nu_p
        self.Sp, self.R = self.S.shape
        self.Q = orth(self.S) if np.linalg.matrix_rank(self.S) > 0 else np.zeros((self.Sp, 0))
        self.L = null_space(self.S.T).T          # conservation laws (rows)
        self.ker = null_space(self.S)            # flux modes

    def stats(self, J, a, x):
        f, b = (a + J) / 2, (a - J) / 2
        K = (f[:, None] * self.nu_p.T - b[:, None] * self.nu_m.T) / x[None, :]
        Q = self.Q
        A = Q.T @ self.S @ K @ Q
        ev = np.linalg.eigvals(A) if A.size else np.array([-1.0])
        stable = bool(np.all(ev.real < -1e-12))
        if not stable:
            return dict(stable=False, P=np.nan, K=K)
        M = np.eye(self.R) - K @ Q @ np.linalg.solve(A, Q.T @ self.S)
        # range(M^T) = ker(Q^T K^T)  (M is a projection); computed without inverting A
        V = null_space(Q.T @ K.T) if Q.shape[1] else np.eye(self.R)
        g = V.T @ J
        H = V.T @ (a[:, None] * V)
        P = float(g @ np.linalg.solve(H, g))
        return dict(stable=True, P=P, K=K, M=M, C=M @ np.diag(a) @ M.T)

    def active_species(self, J, tol=1e-12):
        q = J ** 2 / 1.0
        act = np.abs(J) > tol
        return ((self.nu_p + self.nu_m)[:, act].sum(1) > 0)

    def covering_law(self, J, tol=1e-9):
        """Find l in rowspan(L) with l_s >= 1 on active species (LP).  Returns l or None."""
        if self.L.shape[0] == 0:
            return None
        act = self.active_species(J)
        k = self.L.shape[0]
        # variables mu (free); constraints (L^T mu)_s >= 1 for active s
        A_ub = -self.L.T[act]; b_ub = -np.ones(act.sum())
        res = linprog(np.zeros(k), A_ub=A_ub, b_ub=b_ub, bounds=[(None, None)] * k, method="highs")
        if res.status != 0:
            return None
        return self.L.T @ res.x

    def predicted_x(self, J, a, l, eps=1e-6):
        q = J ** 2 / a
        rhs = ((self.nu_p + self.nu_m) * q[None, :]).sum(1) / 2
        x = np.where(rhs > 0, rhs / np.where(np.abs(l) > 0, l, 1), eps)
        return x


def random_crn(rng, Sp, R, open_prob=0.0, maxmol=2):
    """Random reversible mass-action CRN; complexes have molecularity <= maxmol (0 allowed if open)."""
    def complex_():
        if rng.random() < open_prob:
            return np.zeros(Sp)
        v = np.zeros(Sp)
        m = rng.integers(1, maxmol + 1)
        for _ in range(m):
            v[rng.integers(Sp)] += 1
        return v
    for _ in range(1000):
        nu_p = np.zeros((Sp, R)); nu_m = np.zeros((Sp, R))
        for r in range(R):
            c1, c2 = complex_(), complex_()
            while np.array_equal(c1, c2):
                c2 = complex_()
            nu_p[:, r], nu_m[:, r] = c1, c2
        crn = CRN(nu_p, nu_m)
        if crn.ker.shape[1] >= 1:
            return crn
    return None
