"""Adversarial search for a steady state with every enzyme loading <= LOAD and the WRONG determinant sign.
Objective (calibrated, Theorem 14): v = kappa-sign * sum_U detL detRt[U] x^U / sum_U |...|  (stable => v > 0).
Hits are re-verified at 50 digits with e_r = det(V^T M V)."""
import sys, os, itertools, numpy as np, mpmath as mp
from scipy.linalg import null_space
BND = float(os.environ.get("BND", "12"))
NET = sys.argv[1]; LOAD = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0
sys.argv = ["hunt2.py", NET, "none", "0"]
exec(open("hunt2.py").read().split('if stage == "core":')[0])
from enzymatic import cma_max
n = crn.Sp; r = np.linalg.matrix_rank(crn.S); kk = L.shape[0]; R = crn.R
Us = [U for U in itertools.combinations(range(n), kk) if abs(np.linalg.det(L[:, list(U)])) > 1e-9]
dl = np.array([round(np.linalg.det(L[:, list(U)])) for U in Us], float); Ua = np.array(Us)
ix = {s: i for i, s in enumerate(sp)}
enz = sorted({s.split(":")[0] for s in sp if ":" in s}); cpl = {E: [ix[s] for s in sp if s.startswith(E + ":")] for E in enz}
free = [i for i, s in enumerate(sp) if s not in enz]


SIGNS = os.environ.get("SIGNS")
if SIGNS:
    rung_of_conv = [int(c) for c in os.environ["RUNGS"].split(",")]; sg = [int(c) for c in SIGNS.split(",")]
    RB = np.zeros((R, len(sg)))
    for c, rg in enumerate(rung_of_conv): RB[2 * c:2 * c + 2, rg] = sg[rg]
    assert np.allclose(crn.S @ RB, 0), "rung vectors are not flux modes"


def state(p):
    J = (RB @ np.exp(np.clip(p[:k], -BND, BND))) if SIGNS else crn.ker @ p[:k]; a = np.abs(J) * (1 + np.exp(np.clip(p[k:k + R], -BND, BND)))
    f, b = (a + J) / 2, (a - J) / 2
    x = np.zeros(n); x[free] = np.exp(np.clip(p[k + R:k + R + len(free)], -BND, BND))
    u = np.exp(np.clip(p[k + R + len(free):], -BND, BND))
    LD = {kv.split('=')[0]: float(kv.split('=')[1]) for kv in os.environ['LOADS'].split(',')} if os.environ.get('LOADS') else {}
    for j, E in enumerate(enz): x[ix[E]] = sum(x[c] for c in cpl[E]) / LD.get(E, LOAD) + u[j]
    return f, b, x


def val(p):
    f, b, x = state(p)
    N = crn.S @ (f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T)
    Rt = np.linalg.svd(N)[2][-kk:, :].T
    lx = np.log(x)
    terms = dl * np.linalg.det(Rt[Ua, :]) * np.exp(lx[Ua].sum(1) - lx.max() * kk)
    s1, _ = np.linalg.slogdet(crn.Q.T @ N @ crn.Q)          # e_r at x = 1: sign = kappa-sign * sign(sum_U dl detRt)
    w1 = (dl * np.linalg.det(Rt[Ua, :])).sum()
    sk = np.sign(s1) * np.sign(w1) * (-1) ** r
    return float(sk * terms.sum() / np.abs(terms).sum())


def verify(p, dps=50):
    mp.mp.dps = dps; f, b, x = state(p)
    Kt = mp.matrix((f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T).tolist()); M = mp.matrix(crn.S.tolist()) * Kt
    for j in range(n):
        for i in range(n): M[i, j] /= x[j]
    V = mp.matrix(null_space(L).tolist()); return (-1) ** r * mp.det(V.T * M * V), f, b, x


dim = k + R + len(free) + len(enz)
g, gx = cma_max(lambda p: -val(p), dim, sigma0=2.0, restarts=int(os.environ.get("RS", "6")), budget=int(os.environ.get("BUD", "20000")), seed=1)
v, f, b, x = verify(gx)
load = {E: sum(x[c] for c in cpl[E]) / x[ix[E]] for E in enz}
print(f"{NET} (loading <= {LOAD}): min calibrated value {-g:+.4f}; 50-digit (-1)^r e_r = {mp.nstr(v, 6)} "
      f"-> {'WRONG SIGN (counterexample)' if v < 0 else 'stable sign'}")
print("   loadings:", {E: round(l, 4) for E, l in load.items()})
np.save(f"hunt_{NET}_{LOAD}.npy", gx)
