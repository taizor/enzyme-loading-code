"""General-n structure of the forward leading term.  E(t) = (S K) on the non-law rows is AFFINE in the large rate
b* = t/2 of the single equilibrium step (P:A1 -> A0 + P): E(t) = E0 + b* sigma delta^T (rank one).  With the chart
C = {E1, P:A1, B0, P} and N = complement, the leading coefficient is (const) * beta_N * (W - a), beta_N = coefficient of
b* in det E(t)[:, N].  Here we compute beta_N, det E0[:, N], det L[:, C], det L[:, Prow] for many sizes."""
import numpy as np, sympy as sp_, itertools, sys
from famlaws import build_ext, family_laws
from face_gen import motif

def data(nu, nd):
    conv, A, B, K = motif(nu, nd)
    crn, species = build_ext(conv); n, R = crn.nu_p.shape
    nup = np.rint(crn.nu_p).astype(int); num = np.rint(crn.nu_m).astype(int); S = num - nup
    L, _, _ = family_laws(crn); L = np.rint(L).astype(int); k = L.shape[0]
    Prow = next(P for P in itertools.combinations(range(n), k) if abs(round(np.linalg.det(L[:, list(P)]))) >= 1)
    rows = [i for i in range(n) if i not in Prow]
    bs = sp_.Symbol("b")
    qstar = [2 * c + 1 for c, (E, Sx, Px) in enumerate(conv) if E == "P" and Sx == A[1] and Px == A[0]][0]
    E = sp_.zeros(len(rows), n)
    for a_, i in enumerate(rows):
        for q in range(R):
            if S[i, q] == 0: continue
            f = 1 + (bs if q == qstar else 0); b = bs if q == qstar else 0
            for j in range(n):
                E[a_, j] += S[i, q] * (f * nup[j, q] - b * num[j, q])
    ix = {s: i for i, s in enumerate(species)}
    C = [ix["E1"], ix[f"P:{A[1]}"], ix[B[0]], ix["P"]]
    N = [j for j in range(n) if j not in C]
    dN = sp_.Poly(sp_.expand(E[:, N].det(method="berkowitz")), bs)
    beta = dN.coeff_monomial(bs); d0 = dN.coeff_monomial(1)
    detLC = int(round(np.linalg.det(L[:, C]))); detLP = int(round(np.linalg.det(L[:, list(Prow)])))
    r = n - k
    return beta, d0, dN.degree(), detLC, detLP, r, [species[i] for i in Prow]

for nu, nd in [(a, b) for a in range(1, 6) for b in range(1, 5) if a + b <= 7]:
    beta, d0, deg, detLC, detLP, r, pr = data(nu, nd)
    print(f"({nu},{nd}): beta_N = {beta}, det E0[:,N] = {d0}, deg_b = {deg}, det L[:,C] = {detLC}, det L[:,Prow] = {detLP}, r = {r}, "
          f"(-1)^r beta detLC / detLP = {(-1)**r * beta * detLC / detLP}", flush=True)
