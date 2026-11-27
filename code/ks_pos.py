"""Kinase sharing along a path, motif KS(n_up, n_down): K phosphorylates A_0..A_nu (phosphatase F1); the top form A_nu
AND K both phosphorylate B_0..B_nd (phosphatase F2).  Kernel of S K~ (rates with arbitrary flux directions; on every B
rung the flux splits between the two kinase routes, J_K + J_A = J_F2).
Claim tested: every B-species row lies in  z_{B_0} + span{d_K, d_A},  d_K = z_K - z_F2, d_A = z_{A_nu} - z_F2,
so B positions are 2-dimensional; A rows follow the one-route rule (one position each).  Usage: ks_pos.py nu nd"""
import sys, numpy as np
from scipy.linalg import null_space
from famlaws import build_ext
def network(nu, nd):
    A = [f"A{i}" for i in range(nu + 1)]; B = [f"B{k}" for k in range(nd + 1)]; At = A[-1]
    conv = [("K", A[i], A[i + 1]) for i in range(nu)] + [("F1", A[i + 1], A[i]) for i in range(nu)]
    conv += [(At, B[k], B[k + 1]) for k in range(nd)] + [("K", B[k], B[k + 1]) for k in range(nd)] + [("F2", B[k + 1], B[k]) for k in range(nd)]
    return conv, A, B
def rates(conv, nu, nd, rng, spread=1.5):
    """fluxes: A rung i: J (kinase) = J (phosphatase); B rung k: J_A + J_K = J_F2, each of free sign."""
    R = len(conv); Jc = np.zeros(R)
    for i in range(nu): j = rng.normal(); Jc[i] = j; Jc[nu + i] = j
    o = 2 * nu
    for k in range(nd):
        ja, jk = rng.normal(), rng.normal(); Jc[o + k] = ja; Jc[o + nd + k] = jk; Jc[o + 2 * nd + k] = ja + jk
    J = np.repeat(Jc, 2)                                    # each conversion: binding and catalytic reaction carry J
    a = np.abs(J) + np.exp(rng.normal(0, spread, 2 * R)); return (a + J) / 2, (a - J) / 2
if __name__ == "__main__":
    nu, nd = int(sys.argv[1]), int(sys.argv[2]); conv, A, B = network(nu, nd)
    crn, sp = build_ext(conv); S = crn.nu_m - crn.nu_p; ix = {s: i for i, s in enumerate(sp)}
    rng = np.random.default_rng(1); worst = 0; dims = set()
    for trial in range(50):
        f, b = rates(conv, nu, nd, rng)
        Kt = f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T
        Th = null_space(S @ Kt); dims.add(Th.shape[1])
        z = {s: Th[ix[s]] for s in sp}
        dK = z["K"] - z["F2"]; dA = z[A[-1]] - z["F2"]; base = z[B[0]]
        P = np.column_stack([dK, dA]); rows = []
        for s in sp:
            parts = s.split(":")
            if parts[-1] not in B: continue
            if len(parts) == 1: rows.append(z[s] - base)                    # free form
            else: rows.append(z[s] - z[parts[0]] - base)                    # complex E:S, offset by the enzyme row
        M = np.array(rows); coef, *_ = np.linalg.lstsq(P, M.T, rcond=None)
        worst = max(worst, np.abs(P @ coef - M.T).max() / max(1e-12, np.abs(M).max()))
    print(f"KS({nu},{nd}): species {len(sp)}, kernel dims {dims}; max residual of B rows outside z_B0 + span(d_K, d_A): {worst:.1e}")
