"""Principal-minor-normalised core determinant (no term expansion needed):
   Dpm = (-1)^r * sum_T det M[T,T] / sum_T |det M[T,T]|,   |T| = r = rank S,
summing only over T with det U[T,:] != 0 (U: column-space basis of S), via det M[T,T] = det U[T,:] det (V K)[:,T]."""
import itertools, numpy as np


class PMNorm:
    def __init__(self, crn, tol=1e-9):
        S = crn.S.astype(float); n, R = S.shape
        Uf, sv, Vt = np.linalg.svd(S)
        r = int((sv > tol * sv.max()).sum())
        U = Uf[:, :r] * sv[:r]; V = Vt[:r, :]           # S = U V
        Ts = []; uT = []
        for T in itertools.combinations(range(n), r):
            d = np.linalg.det(U[list(T), :])
            if abs(d) > 1e-9: Ts.append(T); uT.append(d)
        self.T = np.array(Ts); self.uT = np.array(uT); self.V = V; self.r = r; self.crn = crn
        self.sgn = (-1) ** r

    def __call__(self, f, b, x):
        crn = self.crn
        K = (f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T) / x[None, :]
        VK = self.V @ K                                   # r x n
        # balance columns to keep determinants in range (the ratio is invariant to column scaling? no -> scale per T)
        sub = VK[:, self.T]                                # r x nT x r
        sub = np.transpose(sub, (1, 0, 2))                 # nT x r x r
        s, ld = np.linalg.slogdet(sub)
        m = ld.max()
        vals = self.uT * s * np.exp(ld - m)
        den = np.abs(vals).sum()
        return self.sgn * vals.sum() / den if den > 0 else 0.0


if __name__ == "__main__":
    import sys, time
    from famlaws import build_ext
    from poscheck import futile
    from satdet import det_evaluator
    conv, rung = futile(int(sys.argv[1])); crn, sp = build_ext(conv)
    t0 = time.time(); P = PMNorm(crn); print("valid T:", len(P.T), f"({time.time()-t0:.1f}s)")
    D, T = det_evaluator(crn, cache=f"coredet_{sys.argv[1]}site.pkl")
    rng = np.random.default_rng(0)
    for _ in range(5):
        J = crn.ker @ rng.normal(0, 1, crn.ker.shape[1]); a = np.abs(J) + np.exp(rng.normal(0, 2, crn.R))
        x = np.exp(rng.normal(0, 2, crn.Sp)); f, b = (a + J) / 2, (a - J) / 2
        print(f"  exact-normalised {D(f, b, x):+.4f}   principal-minor-normalised {P(f, b, x):+.4f}")
