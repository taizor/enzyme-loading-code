"""Fast principal-minor-normalised core determinant via the compound identity
   det M[T,T] = kappa * det L[:,U] * det Rt[U,:] / prod_{s in T} x_s,   U = complement of T,
so  sum_T det M[T,T] / sum_T |det M[T,T]| = sign(kappa) * sum_U w_U / sum_U |w_U|,  w_U = det L[:,U] det Rt[U,:] x^U.
sign(kappa) from one exact evaluation of the core determinant at x = 1."""
import itertools, numpy as np


class PMFast:
    def __init__(self, crn, L):
        self.crn = crn; self.L = L; n = crn.Sp; k = L.shape[0]
        self.r = np.linalg.matrix_rank(crn.S); self.k = k
        Us = []; dl = []
        for U in itertools.combinations(range(n), k):
            v = np.linalg.det(L[:, list(U)])
            if abs(v) > 1e-9: Us.append(U); dl.append(v)
        self.U = np.array(Us); self.dl = np.array(dl); self.sgn = (-1) ** self.r

    def __call__(self, f, b, x, return_parts=False):
        crn = self.crn
        Kt = f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T
        N = crn.S @ Kt
        u, s, vt = np.linalg.svd(N)
        Rt = vt[-self.k:, :].T                         # right null space (n x k)
        # kappa sign from the exact core determinant at x = 1
        A1 = crn.Q.T @ N @ crn.Q
        s1, _ = np.linalg.slogdet(A1)
        w1 = (self.dl * np.linalg.det(Rt[self.U, :])).sum()
        sk = np.sign(s1) * np.sign(w1)
        lx = np.log(x)
        dR = np.linalg.det(Rt[self.U, :])              # nU
        lw = lx[self.U].sum(1); lw -= lw.max()
        w = self.dl * dR * np.exp(lw)
        val = self.sgn * sk * w.sum() / np.abs(w).sum()
        return (val, sk, w) if return_parts else val


if __name__ == "__main__":
    import sys, time
    sys.argv = ["hunt2.py", sys.argv[1], "none", "0"]
    exec(open("hunt2.py").read().split('if stage == "core":')[0])
    from pmnorm import PMNorm
    t0 = time.time(); P = PMNorm(crn); F = PMFast(crn, L); print(f"setup {time.time()-t0:.1f}s, U-sets {len(F.U)}")
    rng = np.random.default_rng(5)
    for t in range(6):
        J = crn.ker @ rng.normal(0, 1, k); a = np.abs(J) + np.exp(rng.normal(0, 2, crn.R)); f_, b_ = (a + J) / 2, (a - J) / 2
        x = demand(crn, J, a) / (L.T @ np.exp(rng.normal(0, 2, L.shape[0])))
        t1 = time.time(); v1 = P(f_, b_, x); t2 = time.time(); v2 = F(f_, b_, x); t3 = time.time()
        print(f"  pm {v1:+.6f} ({(t2-t1)*1e3:.1f} ms)   fast {v2:+.6f} ({(t3-t2)*1e3:.1f} ms)")
