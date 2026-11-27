"""Shared-phosphatase cascade counterexample: eigenvalues at 50 digits and ODE runs from both sides of the saddle."""
import os, sys, numpy as np, mpmath as mp, json
os.environ.update(BND="6", SIGNS="1,1", RUNGS="0,0,1,1")
sys.argv = ["sign_hunt.py", "sharedP1", "1.0"]
exec(open("sign_hunt.py").read().split("dim = k + R")[0])
from scipy.integrate import solve_ivp
from scipy.linalg import null_space
p = np.load("hunt_sharedP1_bnd6.npy"); f, b, x = state(p)
kp = f / np.prod(x[:, None] ** crn.nu_p, 0); km = b / np.prod(x[:, None] ** crn.nu_m, 0)
mp.mp.dps = 50
M = mp.matrix(n, n)
for i in range(n):
    for j in range(n):
        M[i, j] = sum(crn.S[i, r_] * (f[r_] * crn.nu_p[j, r_] - b[r_] * crn.nu_m[j, r_]) for r_ in range(R)) / x[j]
Q = mp.matrix(crn.Q.tolist()); ev = mp.eig(Q.T * M * Q, left=False, right=False)
ev = sorted(ev, key=lambda z: -mp.re(z))
print("class eigenvalues (largest real parts, 50 digits):", [mp.nstr(z, 6) for z in ev[:3]])
print("state:", {s: float(f"{x[i]:.4g}") for i, s in enumerate(sp)})
load = {E: sum(x[c] for c in cpl[E]) / x[ix[E]] for E in enz}; print("loadings:", {E: round(v, 4) for E, v in load.items()})
def rhs(t, y):
    y = np.maximum(y, 0); v = kp * np.prod(y[:, None] ** crn.nu_p, 0) - km * np.prod(y[:, None] ** crn.nu_m, 0)
    return crn.S @ v
Mf = np.array(M.tolist(), float); w, Vv = np.linalg.eig(crn.Q.T @ Mf @ crn.Q); i0 = np.argmax(w.real)
vec = crn.Q @ Vv[:, i0].real; vec /= np.abs(vec / x).max()
print("unstable direction (relative):", {s: round(float(vec[i] / x[i]), 3) for i, s in enumerate(sp) if abs(vec[i] / x[i]) > 1e-3})
tau = 1 / w.real[i0]; ends = []
for sgn in (+1, -1):
    y0 = x + sgn * 1e-4 * vec
    sol = solve_ivp(rhs, (0, 400 * tau), y0, method="Radau", rtol=1e-10, atol=1e-14 * x.min())
    yT = sol.y[:, -1]; ends.append(yT)
    dist = np.abs(np.log(np.maximum(yT, 1e-300) / x)).max()
    print(f"perturb {'+' if sgn > 0 else '-'}: t = {sol.t[-1]:.3g} (={sol.t[-1]/tau:.0f} tau), success {sol.success}, "
          f"max |log(x_T/x*)| = {dist:.3f}, |dx/dt|/x at end = {np.abs(rhs(0, yT) / yT).max():.2e}")
    print("     end state:", {s: float(f"{yT[i]:.4g}") for i, s in enumerate(sp)})
print("conservation laws preserved:", [float(f"{np.abs(L @ (e - x)).max():.1e}") for e in ends])
json.dump(dict(species=sp, x=x.tolist(), kplus=kp.tolist(), kminus=km.tolist(), reactions="build_ext(sharedP1)"),
          open("counterexample_sharedP.json", "w"), indent=1)
