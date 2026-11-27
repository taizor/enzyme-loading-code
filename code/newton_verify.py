"""Follow a separating direction w found by newton.py: build the exact steady state with every certificate variable
v = t^{w_v} (t = e^s), enzymes at [E] = u_E + W*sum(complexes) (loading <= 1/W), and evaluate (-1)^r e_r at high
precision.  Negative for large s => genuine wrong-sign states at loading <= 1/W."""
import sys, itertools, numpy as np, mpmath as mp
from scipy.linalg import null_space
from gencert import MODULES, conformal_rays
from enzymatic import build

name, W = sys.argv[1], float(sys.argv[2])
sigma = tuple(int(v) for v in sys.argv[3].split(","))
wdir = eval(sys.argv[4])        # dict variable -> weight
conv = MODULES[name]
crn, sp = build(conv); n, R = crn.Sp, crn.R; r = np.linalg.matrix_rank(crn.S)
subs = sorted({s for _, S, P in conv for s in (S, P)})
Sc = np.zeros((len(subs), len(conv)))
for c, (_, S, P) in enumerate(conv): Sc[subs.index(S), c] -= 1; Sc[subs.index(P), c] += 1
rays = conformal_rays(null_space(Sc), np.array(sigma))
enz = sorted({E for E, _, _ in conv}); cpl = {E: [s for s in sp if s.startswith(E + ":")] for E in enz}
L = null_space(crn.S.T).T


def evaluate(s, dps=120):
    mp.mp.dps = dps
    val = lambda v: mp.e ** (mp.mpf(wdir.get(v, 0.0)) * s)
    lam = [val(f"l{k}") for k in range(len(rays))]
    Jc = [sum(lam[k] * mp.mpf(rays[k][c]) for k in range(len(rays))) for c in range(len(conv))]
    f = [None] * R; b = [None] * R
    for q in range(R):
        c = q // 2
        if sigma[c] > 0: b[q] = val(f"b{q}"); f[q] = b[q] + Jc[c]
        else: f[q] = val(f"f{q}"); b[q] = f[q] - Jc[c]          # Jc < 0
    x = {s_: val(s_) for s_ in sp if s_ not in enz}
    for E in enz: x[E] = val(f"u_{E}") + W * sum(x[cc] for cc in cpl[E])
    X = [x[s_] for s_ in sp]
    N = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            N[i, j] = sum(crn.S[i, q] * (f[q] * crn.nu_p[j, q] - b[q] * crn.nu_m[j, q]) for q in range(R) if crn.S[i, q] != 0)
    M = N.copy()
    for j in range(n):
        for i in range(n): M[i, j] = N[i, j] / X[j]
    V = mp.matrix(null_space(L).tolist())
    er = mp.det(V.T * M * V)
    load = {E: float(sum(x[cc] for cc in cpl[E]) / x[E]) for E in enz}
    # steady-state check: S (f - b) = 0
    res = max(abs(sum(crn.S[i, q] * (f[q] - b[q]) for q in range(R))) for i in range(n)) / max(abs(fq) for fq in f)
    return (-1) ** r * er, load, float(res)


for s in (2, 5, 10, 20, 40):
    v, load, res = evaluate(s)
    print(f"s={s:3d}: (-1)^r e_r = {mp.nstr(v, 6):>14}  -> {'WRONG SIGN' if v < 0 else 'stable'};  loadings {{{', '.join(f'{k}: {x:.3g}' for k, x in load.items())}}};  flux residual {res:.1e}", flush=True)
