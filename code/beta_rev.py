"""Reversed family: E(t) on non-law rows with upstream fluxes -1 (larger rate b = 1, smaller f -> 0), downstream +1
(f = 1, b -> 0) except the two top downstream releases at equilibrium (large b1, b2).  Chart C = {A0, K:B_{m-1}, E1, P}.
Prints det E(t)[:, N] (expected +-(1+b1)(1+b2)), det L[:, sorted C], det L[:, Prow], and the Laplace sign eps_C."""
import numpy as np, sympy as sp_, itertools
from famlaws import build_ext, family_laws
from face_gen import motif

def rev_data(nu, nd):
    conv, A, B, K = motif(nu, nd)
    crn, species = build_ext(conv); n, R = crn.nu_p.shape
    nup = np.rint(crn.nu_p).astype(int); num = np.rint(crn.nu_m).astype(int); S = num - nup
    L, _, _ = family_laws(crn); L = np.rint(L).astype(int); k = L.shape[0]
    Prow = next(P for P in itertools.combinations(range(n), k) if abs(round(np.linalg.det(L[:, list(P)]))) >= 1)
    rows = [i for i in range(n) if i not in Prow]
    b1, b2 = sp_.symbols("b1 b2")
    big = {}
    for c, (E, Sx, Px) in enumerate(conv):
        if E == K and Sx == B[nd - 1] and Px == B[nd]: big[2 * c + 1] = b1
        if E == "P" and Sx == B[nd] and Px == B[nd - 1]: big[2 * c + 1] = b2
    Emat = sp_.zeros(len(rows), n)
    for a_, i in enumerate(rows):
        for q in range(R):
            if S[i, q] == 0: continue
            up = q // 2 < 2 * nu
            if q in big: f, b = 1 + big[q], big[q]
            elif up: f, b = 0, 1
            else: f, b = 1, 0
            for j in range(n): Emat[a_, j] += S[i, q] * (f * nup[j, q] - b * num[j, q])
    ix = {s: i for i, s in enumerate(species)}
    C = sorted([ix[A[0]], ix[f"{K}:{B[nd - 1]}"], ix["E1"], ix["P"]])
    N = [j for j in range(n) if j not in C]
    dN = sp_.factor(Emat[:, N].det(method="berkowitz"))
    detLC = int(round(np.linalg.det(L[:, C]))); detLP = int(round(np.linalg.det(L[:, list(Prow)])))
    eps = (-1) ** (sum(p + 1 for p in Prow) + sum(c + 1 for c in C))
    return dN, detLC, detLP, eps, n - k

for nu, nd in [(a, b) for a in range(1, 5) for b in range(1, 4) if a + b <= 6]:
    dN, dLC, dLP, eps, r = rev_data(nu, nd)
    print(f"({nu},{nd}) rev: det E[:,N] = {dN}, det L[:,C] = {dLC}, det L[:,P] = {dLP}, eps_C = {eps}, r = {r}, "
          f"(-1)^r eps detLC/detLP * sign = {(-1)**r * eps * dLC * dLP}", flush=True)
