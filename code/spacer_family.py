"""Explicit 'spacer' family (uniformly driven): rung 0 carries the kinase demand, rungs 1..n-2 are fully driven
low-flux spacers, the last rung has near-equilibrium kinase steps and a large flux (phosphatase demand).
Predicted: Delta_FE -> n-2, G/T -> 2(n-3) at full loading  (unstable for n >= 4, marginal for n = 3)."""
import sys, numpy as np, mpmath as mp
from effpos import G_sat
from enzymatic import build
from poscheck import futile
from famlaws import demand
from verify_ratio import indep_cols


def family(n, Gd=np.exp(10), eta=1e-4, M=1e3, eps=1e-6):
    t = lambda G: (G - 1) / (G + 1)
    f = np.zeros(4 * n); b = np.zeros(4 * n)
    for i in range(n):
        if i == 0: j, GE1, GE2, GF1, GF2 = 1.0, Gd, Gd, Gd, Gd
        elif i < n - 1: j, GE1, GE2, GF1, GF2 = eps, Gd, Gd, Gd, Gd
        else:
            Geq = (1 + eta) / (1 - eta)              # t = eta : near-equilibrium kinase steps
            j, GE1, GE2, GF1, GF2 = M, Geq, Geq, Gd, Gd
        for r, G in ((2 * i, GE1), (2 * i + 1, GE2), (2 * n + 2 * i, GF1), (2 * n + 2 * i + 1, GF2)):
            b[r] = j / (G - 1.0); f[r] = G * b[r]
    return f, b


if __name__ == "__main__":
    for n in [3, 4, 5, 6]:
        f, b = family(n)
        al = be = 1e6                       # loadings rho = alpha/(alpha+1) -> 1
        g, I = G_sat(n, f, b, al, be)
        print(f"n={n}: G/T = {g:+.4f} (prediction 2(n-3) = {2*(n-3)}),  Delta_FE = {I['DFE']:.4f} (n-2 = {n-2}),  "
              f"Delta_SE = {I['DSE']:.4f},  d_E/T = {I['dE']/(I['dE']+I['dF']):.2e}")
    # exact check of the n = 4 member: eigenvalues at 60 digits
    n = 4; mp.mp.dps = 60
    conv, rung = futile(n); crn, species = build(conv)
    f, b = family(n); J, a = f - b, f + b
    ell = np.array([1e6 if s == "E" else 1e6 if s == "F" else 1e6 + 1 if s.startswith("E:") else 1e6 + 1 if s.startswith("F:") else 1.0 for s in species])
    x = demand(crn, J, a) / ell
    fm = [mp.mpf(float(v)) for v in f]; bm = [mp.mpf(float(v)) for v in b]; xm = [mp.mpf(float(v)) for v in x]
    K = mp.matrix(crn.R, crn.Sp)
    for i in range(crn.R):
        for s in range(crn.Sp):
            K[i, s] = (fm[i] * int(crn.nu_p[s, i]) - bm[i] * int(crn.nu_m[s, i])) / xm[s]
    Mm = mp.matrix(crn.S.astype(int).tolist()) * K
    cols = indep_cols(crn.S.astype(float)); B = mp.matrix(crn.Sp, len(cols))
    for s in range(crn.Sp):
        for jj, cj in enumerate(cols): B[s, jj] = int(crn.S[s, cj])
    A = mp.inverse(B.T * B) * B.T * Mm * B
    ev = sorted(mp.eig(A, left=False, right=False), key=lambda e: -mp.re(e))
    print("n=4 spacer member, 60-digit leading eigenvalues:", [mp.nstr(e, 6) for e in ev[:3]])
