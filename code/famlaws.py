"""Natural (nonnegative) conservation laws of enzymatic networks built by enzymatic.build / build_ext:
one law per 'family' (connected component of free species under conversions S->P and extra reactions),
ell^F_s = number of family-F units in species s  (a complex E:S carries one unit of E's family and one of S's).
A precision-saturating state is x = d / ell with ell = sum_F c_F ell^F, c_F > 0 (full observation).
Also: build_ext(conversions, extra) with extra reactions given as (lhs dict, rhs dict)."""
import numpy as np
from crn import CRN


def build_ext(conversions, extra=()):
    species = []
    def add(s):
        if s not in species: species.append(s)
    for E, S, P in conversions:
        add(S); add(P); add(E); add(f"{E}:{S}")
    for lhs, rhs in extra:
        for s in list(lhs) + list(rhs): add(s)
    ix = {s: i for i, s in enumerate(species)}
    rx = []
    for E, S, P in conversions:
        C = f"{E}:{S}"
        rx.append(({S: 1, E: 1}, {C: 1})); rx.append(({C: 1}, {P: 1, E: 1}))
    rx += list(extra)
    nu_p = np.zeros((len(species), len(rx))); nu_m = np.zeros((len(species), len(rx)))
    for r, (lhs, rhs) in enumerate(rx):
        for s, c in lhs.items(): nu_p[ix[s], r] += c
        for s, c in rhs.items(): nu_m[ix[s], r] += c
    return CRN(nu_p, nu_m), species


def family_laws(crn, tol=1e-9):
    """Nonnegative integer basis of ker S^T found greedily by LP (minimal semi-positive invariants)."""
    from scipy.optimize import linprog
    from scipy.linalg import null_space
    St = crn.S.T; n = crn.Sp
    laws = []
    for s in range(n):
        if any(l[s] > tol for l in laws): continue
        # minimise total mass subject to S^T l = 0, l >= 0, l_s = 1
        A_eq = np.vstack([St, np.eye(n)[s]]); b_eq = np.r_[np.zeros(St.shape[0]), 1.0]
        res = linprog(np.ones(n), A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * n, method="highs")
        if res.status == 0:
            laws.append(np.round(res.x, 9))
    L = np.array(laws)
    r = np.linalg.matrix_rank(L) if len(L) else 0
    return L, r, crn.L.shape[0]


def demand(crn, J, a):
    return 0.5 * ((crn.nu_p + crn.nu_m) * (J ** 2 / a)[None, :]).sum(1)


if __name__ == "__main__":
    from lyap_check import nets
    for name, conv in nets.items():
        crn, sp = build_ext(conv)
        L, r, k = family_laws(crn)
        print(name, "laws found", len(L), "rank", r, "dim ker S^T", k)
        for l in L: print("   ", {sp[i]: v for i, v in enumerate(l) if v > 1e-9})
