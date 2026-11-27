"""Explicit counterexample family for the REVERSED-upstream mechanism (shared phosphatase P, n-site upstream cycle
driven by E1, single downstream cycle driven by K = An).  Upstream rungs carry flux -1 (P acts as the kinase),
downstream +1.  Regimes: all reactions irreversible (a/|J| - 1 = e^{-s}) except the downstream releases
K:B0 -> B1 + K and P:B1 -> B0 + P (e^{+s}).  Scales: A0 ~ e^{s}, K:B0 ~ e^{0.5 s}, E1:Aj ~ 1, P:B1 ~ 1, everything
else e^{-s}; enzymes: [E1] = W [E1:Aj] + tiny, [P] = W [P:B1] + tiny (loading exactly 1/W in the limit),
[K] = 2W [K:B0] (loading 1/(2W)).  Exact steady states by construction.
Prediction: wrong determinant sign iff W < W_rev(n) = largest root of W^2 - (3n - 3) W - 2(2n - 1)."""
import sys, numpy as np, mpmath as mp
from famlaws import build_ext, family_laws
from scipy.linalg import null_space


def rev_family(n, W, s, j=None, dps=150, nd=1):
    j = n - 1 if j is None else j
    mp.mp.dps = dps
    conv = [("E1", f"A{i}", f"A{i+1}") for i in range(n)] + [("P", f"A{i+1}", f"A{i}") for i in range(n)]
    K = f"A{n}"; conv += [(K, f"B{q}", f"B{q+1}") for q in range(nd)] + [("P", f"B{q+1}", f"B{q}") for q in range(nd)]
    crn, sp = build_ext(conv); L, _, _ = family_laws(crn)
    N, R = crn.Sp, crn.R; r = np.linalg.matrix_rank(crn.S)
    e = lambda c: mp.e ** (mp.mpf(c) * s)
    J = [mp.mpf(-1)] * (4 * n) + [mp.mpf(1)] * (4 * nd)
    ratio = [e(-1)] * R
    ck = 2 * n + (nd - 1); cp = 2 * n + 2 * nd - 1   # conversions K: B_{nd-1} -> B_nd and P: B_nd -> B_{nd-1}
    ratio[2 * ck + 1] = e(1); ratio[2 * cp + 1] = e(1)
    a = [abs(J[q]) * (1 + ratio[q]) for q in range(R)]
    f = [(a[q] + J[q]) / 2 for q in range(R)]; b = [(a[q] - J[q]) / 2 for q in range(R)]
    x = {q: e(-1) for q in sp}
    x["A0"] = e(1); x[f"{K}:B{nd-1}"] = e(0.5); x[f"E1:A{j}"] = e(0); x[f"P:B{nd}"] = e(0)
    for E, extra in (("E1", e(-1)), ("P", e(-1))):
        x[E] = W * sum(x[c] for c in sp if c.startswith(E + ":")) + extra
    x[K] = 2 * W * sum(x[c] for c in sp if c.startswith(K + ":"))
    X = [x[q] for q in sp]
    Nm = mp.matrix(N, N)
    for i in range(N):
        for k in range(N):
            Nm[i, k] = sum(crn.S[i, q] * (f[q] * crn.nu_p[k, q] - b[q] * crn.nu_m[k, q]) for q in range(R) if crn.S[i, q] != 0)
    M = Nm.copy()
    for k in range(N):
        for i in range(N): M[i, k] = Nm[i, k] / X[k]
    V = mp.matrix(null_space(L).tolist())
    er = (-1) ** r * mp.det(V.T * M * V)
    resid = max(abs(sum(crn.S[i, q] * J[q] for q in range(R))) for i in range(N))
    load = {E: float(sum(x[c] for c in sp if c.startswith(E + ":")) / x[E]) for E in ("E1", "P", K)}
    return er, load, float(resid)


if __name__ == "__main__":
    nd = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    for n in [int(v) for v in sys.argv[1].split(",")]:
        Wr = (3 * (n - 1) + np.sqrt(9 * (n - 1) ** 2 + 8 * (2 * n - 1))) / 2
        for W in (Wr * 0.98, Wr * 0.999, Wr * 1.001, Wr * 1.02):
            for s in (20, 40):
                er, load, res = rev_family(n, W, s, nd=nd)
                print(f"n_up={n} n_down={nd} W={W:.5f} ({'below' if W < Wr else 'above'} W_rev={Wr:.5f}) s={s}: "
                      f"{'WRONG SIGN' if er < 0 else 'stable'}  loadings {{{', '.join(f'{k}: {v:.4f}' for k, v in load.items())}}}  flux residual {res:.0e}", flush=True)
