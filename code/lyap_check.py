"""Which quadratic Lyapunov function certifies stability at saturating states?
For V_W = 1/2 dx^T W dx, dV/dt <= 0 on the compatibility class  <=>  lambda_max( Sym( Q^T W M Q ) ) <= 0  (in the
W-geometry: use W^{1/2} M W^{-1/2}).  Candidates: W = X^{-1} (relative-entropy Hessian), W = diag(l)/X.
Compare saturating states with generic stable states of the same networks."""
import sys
import numpy as np
from enzymatic import build, saturating_point
from stability import max_re

nets = {
    "dual futile cycle": [("E", "S0", "S1"), ("E", "S1", "S2"), ("F", "S2", "S1"), ("F", "S1", "S0")],
    "MAPK cascade": [("E1", "KKK", "KKKp"), ("E2", "KKKp", "KKK"),
                     ("KKKp", "KK", "KKp"), ("KKKp", "KKp", "KKpp"), ("P2", "KKpp", "KKp"), ("P2", "KKp", "KK"),
                     ("KKpp", "K", "Kp"), ("KKpp", "Kp", "Kpp"), ("P3", "Kpp", "Kp"), ("P3", "Kp", "K")],
}


def jac(crn, J, a, x):
    f, b = (a + J) / 2, (a - J) / 2
    K = (f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T) / x[None, :]
    return crn.S @ K


def sym_max(M, Wdiag, Q):
    """max eigenvalue of the symmetric part of M in the W-inner product, restricted to the compatibility
    class im(S) (spanned by Q)."""
    Wh = np.sqrt(Wdiag); Whi = 1 / Wh
    # transform: z = W^{1/2} dx ; dz/dt = W^{1/2} M W^{-1/2} z ; class: z in W^{1/2} im S
    A = (Wh[:, None] * M) * Whi[None, :]
    B = Wh[:, None] * Q
    B, _ = np.linalg.qr(B)
    H = B.T @ (0.5 * (A + A.T)) @ B
    return np.max(np.linalg.eigvalsh(H)) / np.abs(H).max()


if __name__ == '__main__':
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    for name, conv in nets.items():
        crn, sp = build(conv); k = crn.ker.shape[1]
        res = {"sat X^-1": [], "sat l/X": [], "generic-stable X^-1": []}
        for t in range(1500):
            p = np.r_[rng.normal(0, 1, k), rng.normal(0, 2, crn.R)]
            o = saturating_point(crn, p)
            if o is None: continue
            J, a, d, param, nz, x = o
            B, nu0 = param; l = B @ nu0
            M = jac(crn, J, a, x)
            res["sat X^-1"].append(sym_max(M, 1 / x, crn.Q))
            res["sat l/X"].append(sym_max(M, np.abs(l) / x, crn.Q))
            # generic stable state with the same fluxes
            for _ in range(5):
                xg = np.exp(rng.normal(0, 2, crn.Sp))
                if max_re(crn, J, a, xg) < -1e-6:
                    res["generic-stable X^-1"].append(sym_max(jac(crn, J, a, xg), 1 / xg, crn.Q)); break
        for key, v in res.items():
            v = np.array(v)
            print(f"[{name}] {key:20s}: n={len(v):4d}  fraction with dV/dt<=0 certified: {np.mean(v <= 1e-9):.3f}   "
                  f"max sym-eig {v.max():+.4f}", flush=True)
