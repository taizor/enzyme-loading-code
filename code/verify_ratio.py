"""High-precision (mpmath) verification of the cross/damping ratio R at a given saturating state
x = d / (L^T c).  Basis of the class: independent columns of S (exact integers)."""
import numpy as np
import mpmath as mp
from famlaws import family_laws

mp.mp.dps = 60


def indep_cols(S):
    cols = []; r = 0
    for j in range(S.shape[1]):
        if np.linalg.matrix_rank(S[:, cols + [j]]) > r:
            cols.append(j); r += 1
    return cols


def ratio_mp(crn, J, a, c, L):
    """J, a, c as mp vectors (lists); returns (R_max, top eigen-direction eta)"""
    n, R = crn.Sp, crn.R
    Np = crn.nu_p.astype(int); Nm = crn.nu_m.astype(int); S = Nm - Np; N = Np + Nm
    q = [J[r] ** 2 / a[r] for r in range(R)]
    d = [mp.mpf(0.5) * mp.fsum(N[s, r] * q[r] for r in range(R)) for s in range(n)]
    l = [mp.fsum(mp.mpf(float(L[f, s])) * c[f] for f in range(L.shape[0])) for s in range(n)]
    x = [d[s] / l[s] for s in range(n)]
    cols = indep_cols(S.astype(float))
    B = mp.matrix(n, len(cols))
    for s in range(n):
        for j, cj in enumerate(cols):
            B[s, j] = mp.mpf(int(S[s, cj])) / x[s]
    St = mp.matrix(S.T.tolist()); Nt = mp.matrix(N.T.tolist())
    Y = St * B; Z = Nt * B
    m = len(cols)
    D = mp.matrix(m, m); C = mp.matrix(m, m)
    for i in range(m):
        for j in range(m):
            D[i, j] = mp.fsum(a[r] * Y[r, i] * Y[r, j] for r in range(R))
            C[i, j] = mp.fsum(J[r] * (Y[r, i] * Z[r, j] + Y[r, j] * Z[r, i]) / 2 for r in range(R))
    Lc = mp.cholesky(D)
    Li = mp.inverse(Lc)
    Hm = Li * C * Li.T
    Hm = (Hm + Hm.T) / 2
    E, V = mp.eigsy(Hm)
    k = max(range(m), key=lambda i: E[i])
    xi = Li.T * V[:, k]
    eta = B * xi
    return E[k], eta, x
