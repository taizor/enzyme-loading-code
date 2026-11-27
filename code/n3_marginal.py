"""n = 3 spacer limit: G/T -> 0^- and the leading eigenvalue -> 0^- (never crosses), checked at 80 digits."""
import numpy as np, mpmath as mp
from spacer_family import family
from effpos import G_sat
from enzymatic import build
from poscheck import futile
from famlaws import demand
from verify_ratio import indep_cols
mp.mp.dps = 80
n = 3; conv, rung = futile(n); crn, species = build(conv)
cols = indep_cols(crn.S.astype(float))
for Gd, eta, M, eps in [(np.exp(10), 1e-4, 1e3, 1e-6), (np.exp(14), 1e-6, 1e4, 1e-9), (np.exp(18), 1e-8, 1e5, 1e-12)]:
    f, b = family(n, Gd, eta, M, eps)
    al = be = 1e8
    gT, I = G_sat(n, f, b, al, be)
    J, a = f - b, f + b
    ell = np.array([al if s == "E" else be if s == "F" else al + 1 if s.startswith("E:") else be + 1 if s.startswith("F:") else 1.0 for s in species])
    x = demand(crn, J, a) / ell
    fm = [mp.mpf(float(v)) for v in f]; bm = [mp.mpf(float(v)) for v in b]; xm = [mp.mpf(float(v)) for v in x]
    K = mp.matrix(crn.R, crn.Sp)
    for i in range(crn.R):
        for s in range(crn.Sp):
            K[i, s] = (fm[i] * int(crn.nu_p[s, i]) - bm[i] * int(crn.nu_m[s, i])) / xm[s]
    Mm = mp.matrix(crn.S.astype(int).tolist()) * K
    B = mp.matrix(crn.Sp, len(cols))
    for s in range(crn.Sp):
        for jj, cj in enumerate(cols): B[s, jj] = int(crn.S[s, cj])
    A = mp.inverse(B.T * B) * B.T * Mm * B
    ev = sorted(mp.eig(A, left=False, right=False), key=lambda e_: -mp.re(e_))
    print(f"Gd=e^{np.log(Gd):.0f}, eta={eta:g}: G/T = {gT:+.5f}, Delta_FE = {I['DFE']:.5f}; leading eigenvalue {mp.nstr(ev[0], 6)} (next {mp.nstr(ev[1], 4)})")
