"""Eliminate the complex rows (pivot on their own column) from E(t)[:, N] for the reversed family and print the
reduced matrix, to read off its general structure."""
import numpy as np, sympy as sp_, itertools, sys
from famlaws import build_ext, family_laws
from face_gen import motif

def reduced(nu, nd):
    conv, A, B, K = motif(nu, nd)
    crn, species = build_ext(conv); n, R = crn.nu_p.shape
    nup = np.rint(crn.nu_p).astype(int); num = np.rint(crn.nu_m).astype(int); S = num - nup
    L, _, _ = family_laws(crn); L = np.rint(L).astype(int); k = L.shape[0]
    Prow = next(P for P in itertools.combinations(range(n), k) if abs(round(np.linalg.det(L[:, list(P)]))) >= 1)
    b1, b2 = sp_.symbols("b1 b2"); big = {}
    for c, (E, Sx, Px) in enumerate(conv):
        if E == K and Sx == B[nd - 1] and Px == B[nd]: big[2 * c + 1] = b1
        if E == "P" and Sx == B[nd] and Px == B[nd - 1]: big[2 * c + 1] = b2
    ix = {s: i for i, s in enumerate(species)}
    rows = [i for i in range(n) if i not in Prow]
    C = sorted([ix[A[0]], ix[f"{K}:{B[nd - 1]}"], ix["E1"], ix["P"]]); cols = [j for j in range(n) if j not in C]
    M = sp_.zeros(len(rows), len(cols))
    for a_, i in enumerate(rows):
        for q in range(R):
            if S[i, q] == 0: continue
            if q in big: f, b = 1 + big[q], big[q]
            elif q // 2 < 2 * nu: f, b = 0, 1
            else: f, b = 1, 0
            for c_, j in enumerate(cols): M[a_, c_] += S[i, q] * (f * nup[j, q] - b * num[j, q])
    rn = [species[i] for i in rows]; cn = [species[j] for j in cols]
    det0 = sp_.factor(M.det(method="berkowitz"))
    # eliminate complex rows whose own column has pivot -1
    sign = 1
    while True:
        cand = [(a_, cn.index(rn[a_])) for a_ in range(len(rn)) if ":" in rn[a_] and rn[a_] in cn and M[a_, cn.index(rn[a_])] == -1]
        if not cand: break
        a_, c_ = cand[0]
        sign *= M[a_, c_] * (-1) ** (a_ + c_)
        piv = M[a_, c_]
        Mn = M.copy()
        for i in range(M.rows):
            if i == a_ or M[i, c_] == 0: continue
            Mn[i, :] = M[i, :] - M[i, c_] / piv * M[a_, :]
        Mn.row_del(a_); Mn.col_del(c_); M = Mn
        rn.pop(a_); cn.pop(c_)
    return M.applyfunc(sp_.expand), rn, cn, sign, det0

nu, nd = int(sys.argv[1]), int(sys.argv[2])
M, rn, cn, sign, det0 = reduced(nu, nd)
print(f"({nu},{nd}) rev: det E[:,N] = {det0};  elimination sign factor {sign};  reduced {M.rows}x{M.cols}, det {sp_.factor(M.det())}")
print("cols:", cn)
for i in range(M.rows):
    print(f"  {rn[i]:10s}", "  ".join(f"{cn[j]}:{M[i,j]}" for j in range(M.cols) if M[i,j] != 0))
