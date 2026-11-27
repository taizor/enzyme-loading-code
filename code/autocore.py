"""Formal autocatalysis (Blokhuis, Lacoste, Nghe, PRL 125, 048101 (2020)).
A species set M with oriented reactions R' is autocatalytic if
  (autonomy)     every reaction of R' (in its chosen direction) has a reactant in M and a product in M,
  (productivity) there is g > 0 on R' with (S_M g)_s > 0 for all s in M.
Reversible reactions may be used in either direction."""
import itertools
import numpy as np
from scipy.optimize import linprog


def autocatalytic_cores(nu_p, nu_m, max_report=None):
    Sp, R = nu_p.shape
    S = nu_m - nu_p
    cores = []
    for k in range(1, Sp + 1):
        for M in itertools.combinations(range(Sp), k):
            Mi = list(M)
            cols = []
            for r in range(R):
                for sgn, reac, prod in ((+1, nu_p[:, r], nu_m[:, r]), (-1, nu_m[:, r], nu_p[:, r])):
                    if reac[Mi].sum() > 0 and prod[Mi].sum() > 0:
                        cols.append(sgn * S[Mi, r])
            if not cols:
                continue
            A = np.array(cols).T                       # |M| x (#oriented reactions)
            res = linprog(np.zeros(A.shape[1]), A_ub=-A, b_ub=-np.ones(len(Mi)),
                          bounds=[(0, None)] * A.shape[1], method="highs")
            if res.status == 0:
                cores.append(M)
                if max_report and len(cores) >= max_report:
                    return cores
    return cores


def has_autocatalysis(nu_p, nu_m):
    return len(autocatalytic_cores(nu_p, nu_m, max_report=1)) > 0


if __name__ == "__main__":
    # sanity: A + B -> 2A is autocatalytic; A + B -> C, C -> 2B is (network) autocatalytic in {B, C}
    nu_p = np.array([[1], [1]], float); nu_m = np.array([[2], [0]], float)
    print("A+B->2A:", autocatalytic_cores(nu_p, nu_m))
    nu_p = np.array([[1, 0], [1, 0], [0, 1]], float); nu_m = np.array([[0, 0], [0, 2], [1, 0]], float)
    print("A+B->C, C->2B:", autocatalytic_cores(nu_p, nu_m))
    nu_p = np.array([[1, 0], [1, 0], [0, 1]], float); nu_m = np.array([[0, 1], [0, 1], [1, 0]], float)
    print("A+B<->C (binding):", autocatalytic_cores(nu_p, nu_m))
