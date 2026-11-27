"""Independent check from the exported rate constants: (i) x* is a steady state, (ii) a small perturbation
inside the stoichiometric class grows along the unstable eigenvector (nonlinear ODE, stiff solver)."""
import json, sys, numpy as np
from scipy.integrate import solve_ivp
D = json.load(open(sys.argv[1]))
sp = D["species"]; ix = {s: i for i, s in enumerate(sp)}
x0 = np.array([float(D["x"][s]) for s in sp])
rx = D["reactions"]
kp = np.array([float(r["k_plus"]) for r in rx]); km = np.array([float(r["k_minus"]) for r in rx])
Np = np.zeros((len(sp), len(rx))); Nm = np.zeros((len(sp), len(rx)))
for j, r in enumerate(rx):
    for s, c in r["lhs"].items(): Np[ix[s], j] = c
    for s, c in r["rhs"].items(): Nm[ix[s], j] = c
S = Nm - Np
def rate(x):
    lx = np.log(np.maximum(x, 1e-300))
    return kp * np.exp(Np.T @ lx) - km * np.exp(Nm.T @ lx)
def rhs(t, x): return S @ rate(x)
def jac(t, x):
    v_f = kp * np.exp(Np.T @ np.log(x)); v_b = km * np.exp(Nm.T @ np.log(x))
    return S @ ((v_f[:, None] * Np.T - v_b[:, None] * Nm.T) / x[None, :])
print("relative residual |dx/dt| / max flux at x*:", np.abs(rhs(0, x0)).max() / np.abs(kp * np.exp(Np.T @ np.log(x0))).max())
Jm = jac(0, x0)
Q, _ = np.linalg.qr(S); Q = Q[:, :np.linalg.matrix_rank(S)]
A = Q.T @ Jm @ Q; ev, V = np.linalg.eig(A); i = np.argmax(ev.real)
print("float64 leading eigenvalue on the class:", ev[i])
v = (Q @ V[:, i]).real; v /= np.abs(v / x0).max()
for sgn in (+1, -1):
    eps = 1e-4
    xs = x0 + sgn * eps * v
    T = 6.0 / ev[i].real
    sol = solve_ivp(rhs, (0, T), xs, method="Radau", jac=jac, rtol=1e-10, atol=1e-14 * x0.min(), dense_output=True)
    dev = [np.abs((sol.sol(t) - x0) / x0).max() for t in np.linspace(0, T, 7)]
    print(f"perturbation {sgn:+d}: relative deviation from x* at t = 0, T/6, ..., T:", " ".join(f"{d:.2e}" for d in dev))
