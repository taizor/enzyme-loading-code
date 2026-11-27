"""Independent checks of the general-n safe-side theorem (reversible n-site cycle, all flux directions).
(1) the position kernel Theta (Theorem 16) satisfies (S K~) Theta = 0 exactly up to round-off (60 digits);
(2) sign((-1)^r e_r(J)) == sign(-det moment matrix) on random states;
(3) random states with both loadings <= 1/(n-1): (-1)^r e_r(J) > 0 always;
(4) the position spread functional W*(rates) = max(q_j - p_i, s_k - p_i - 1, q_j - s_k) stays < n - 1."""
import sys, numpy as np, mpmath as mp
from famlaws import build_ext
from effpos import positions
mp.mp.dps = 60
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 7)
def setup(n):
    conv = [("E", f"S{i}", f"S{i+1}") for i in range(n)] + [("F", f"S{i+1}", f"S{i}") for i in range(n)]
    crn, sp = build_ext(conv); return conv, crn, sp
def random_rates(n, R, spread=3.0):
    sg = rng.choice([-1, 1], n); m = np.exp(rng.normal(0, 1, n))
    j = np.concatenate([np.repeat(sg * m, 2), np.repeat(sg * m, 2)])
    a = np.abs(j) + np.exp(rng.normal(0, spread, R)); return (a + j) / 2, (a - j) / 2
def er_sign(crn, sp, f, b, x, r):
    N, R = crn.nu_p.shape
    J = mp.zeros(N, N)
    for q in range(R):
        for j in range(N):
            g1 = mp.mpf(f[q]) * crn.nu_p[j, q] / mp.mpf(x[j]); g2 = mp.mpf(b[q]) * crn.nu_m[j, q] / mp.mpf(x[j])
            if g1 == 0 and g2 == 0: continue
            for i in range(N):
                s = crn.nu_m[i, q] - crn.nu_p[i, q]
                if s: J[i, j] += s * (g1 - g2)
    ev = sorted(mp.eig(J, left=False, right=False), key=lambda z: -abs(z))[:r]
    pr = mp.mpf(1)
    for z in ev: pr *= z
    return int(mp.sign(mp.re(pr) * (-1) ** r)), float(abs(ev[-1]))
def theta(n, sp, f, b):
    PS, PC, PCp, _ = positions(n, f, b)
    T = {"E": (1, 0, 0), "F": (1, -1, 0)}
    for k in range(n + 1): T[f"S{k}"] = (-1, PS[k], 1)
    for i in range(n): T[f"E:S{i}"] = (0, PC[i], 1); T[f"F:S{i+1}"] = (0, PCp[i], 1)
    return np.array([T[s] for s in sp], float), PS, PC, PCp
def moment_det(n, sp, x, PS, PC, PCp):
    ix = {s: i for i, s in enumerate(sp)}
    C = np.array([x[ix[f"E:S{i}"]] for i in range(n)]); D = np.array([x[ix[f"F:S{i+1}"]] for i in range(n)])
    S = np.array([x[ix[f"S{k}"]] for k in range(n + 1)]); xE, xF = x[ix["E"]], x[ix["F"]]
    Mt = np.array([[xE, C @ PC, C.sum()], [xF, D @ PCp - xF, D.sum()], [-S.sum(), S @ PS + C @ PC + D @ PCp, S.sum() + C.sum() + D.sum()]])
    return np.linalg.det(Mt)
if __name__ == "__main__":
  for n in range(2, int(sys.argv[1]) + 1):
      conv, crn, sp = setup(n); N, R = crn.nu_p.shape; r = N - 3
      Smat = crn.nu_m - crn.nu_p
      kern = agree = tot = safe_ok = safe_tot = 0; worst_spread = -9; kmax = 0
      for t in range(300):
          f, b = random_rates(n, R)
          Th, PS, PC, PCp = theta(n, sp, f, b)
          Kt = f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T
          res = np.abs(Smat @ Kt @ Th).max() / (np.abs(Smat @ Kt).max() * np.abs(Th).max()); kmax = max(kmax, res)
          spread = max((PCp[:, None] - PC[None, :]).max(), (PS[:, None] - PC[None, :]).max() - 1, (PCp[:, None] - PS[None, :]).max())
          worst_spread = max(worst_spread, spread)
          if t < 60:
              x = np.exp(rng.normal(0, 2, N)); sg, _ = er_sign(crn, sp, f, b, x, r)
              tot += 1; agree += (sg == (1 if -moment_det(n, sp, x, PS, PC, PCp) > 0 else -1))
              x = np.exp(rng.normal(0, 2, N)); ix = {s: i for i, s in enumerate(sp)}
              for E in "EF":
                  XE = sum(x[ix[s]] for s in sp if s.startswith(E + ":"))
                  x[ix[E]] = (n - 1) * XE * (1 + 10 ** rng.uniform(-8, 0) * rng.integers(0, 2))
              sg, _ = er_sign(crn, sp, f, b, x, r); safe_tot += 1; safe_ok += (sg == 1)
      print(f"n={n}: kernel residual max {kmax:.1e}; sign((-1)^r e_r) = sign(-det Mt) in {agree}/{tot}; "
            f"loading<=1/(n-1) stable sign {safe_ok}/{safe_tot}; max position spread {worst_spread:.4f} (< n-1 = {n-1})", flush=True)

