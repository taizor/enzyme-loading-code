"""Dynamics at a moderate member of the MAPK shared-phosphatase family (lam = 0.5, s = 4): eigenvalues and ODE runs."""
import numpy as np, mpmath as mp, json
from famlaws import build_ext, family_laws
from scipy.integrate import solve_ivp
from scipy.linalg import null_space
lam, s = 0.5, 4.0
conv = [("E1", "KKK", "KKKp"), ("E2", "KKKp", "KKK"),
        ("KKKp", "KK", "KKp"), ("KKKp", "KKp", "KKpp"), ("P", "KKpp", "KKp"), ("P", "KKp", "KK"),
        ("KKpp", "K", "Kp"), ("KKpp", "Kp", "Kpp"), ("P", "Kpp", "Kp"), ("P", "Kp", "K")]
crn, sp = build_ext(conv); L, _, _ = family_laws(crn); n, R = crn.Sp, crn.R
e = lambda c: np.exp(c * s)
J = np.ones(R); ratio = np.full(R, e(-1))
for c, (E, S, P) in enumerate(conv):
    if E == "P" and S == "KKp" and P == "KK": ratio[2 * c + 1] = e(1)
a = J * (1 + ratio); f, b = (a + J) / 2, (a - J) / 2
x = {q: e(-1) for q in sp}; x["P:KKp"] = e(-0.27); x["K"] = e(1); x["Kpp"] = e(0); x["P:Kpp"] = e(0.37)
extra = {"E1": e(0), "E2": e(0), "KKKp": e(0.8), "P": e(-1), "KKpp": e(-0.9)}
for E in extra: x[E] = sum(x[q] for q in sp if q.startswith(E + ":")) / lam + extra[E]
X = np.array([x[q] for q in sp])
kp = f / np.prod(X[:, None] ** crn.nu_p, 0); km = b / np.prod(X[:, None] ** crn.nu_m, 0)
rhs = lambda t, y: crn.S @ (kp * np.prod(np.maximum(y, 0)[:, None] ** crn.nu_p, 0) - km * np.prod(np.maximum(y, 0)[:, None] ** crn.nu_m, 0))
print("steady-state residual |dx/dt|/x:", np.abs(rhs(0, X) / X).max())
M = crn.S @ (f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T) / X[None, :]
Q = crn.Q; w, V = np.linalg.eig(Q.T @ M @ Q); i0 = np.argmax(w.real)
print("largest class eigenvalues:", np.round(sorted(w.real, reverse=True)[:3], 6))
load = {E: sum(x[q] for q in sp if q.startswith(E + ":")) / x[E] for E in extra}
print("loadings (bound/free):", {k: round(v, 4) for k, v in load.items()})
vec = Q @ V[:, i0].real; vec /= np.abs(vec / X).max(); tau = 1 / w.real[i0]
ends = []
for sg in (1, -1):
    sol = solve_ivp(rhs, (0, 300 * tau), X + sg * 1e-3 * vec, method="Radau", rtol=1e-10, atol=1e-14)
    yT = sol.y[:, -1]; ends.append(yT)
    print(f"perturb {'+' if sg > 0 else '-'}: success {sol.success}, residual {np.abs(rhs(0, yT) / yT).max():.1e}, "
          f"Kpp/K_tot = {yT[sp.index('Kpp')] / (L[[i for i in range(L.shape[0]) if L[i, sp.index('K')] > .5][0]] @ yT):.4f}, "
          f"free P = {yT[sp.index('P')]:.4g}, P loading = {sum(yT[sp.index(q)] for q in sp if q.startswith('P:')) / yT[sp.index('P')]:.3g}")
print("saddle: Kpp/K_tot =", round(x["Kpp"] / sum(x[q] for q in sp if q in ("K", "Kp", "Kpp", "KKpp:K", "KKpp:Kp", "P:Kpp", "P:Kp")), 4))
print("conservation laws kept:", [float(np.abs(L @ (y - X)).max() / np.abs(L @ X).max()) for y in ends])
json.dump(dict(species=sp, x=X.tolist(), kplus=kp.tolist(), kminus=km.tolist(), conversions=conv, lam=lam, s=s),
          open("counterexample_mapk_sharedP.json", "w"), indent=1)
