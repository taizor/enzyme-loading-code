"""Which Theorem-14 terms survive at an extremal (threshold-approaching) point?
Evaluates every U-term  dl * det Rt[U,:] * prod_{u in U} x_u  at 50 digits, groups them by sign and prints the
dominant ones (relative size > THR), with the species in U and how each enzyme concentration splits (free part u_E
vs complexes).  Usage: dominant.py NET point.npy lambda BND"""
import os, sys, itertools, numpy as np, mpmath as mp
from scipy.linalg import null_space
NETF, fn, lam, BND = sys.argv[1], sys.argv[2], float(sys.argv[3]), float(sys.argv[4])
THR = float(os.environ.get("THR", "1e-6")); mp.mp.dps = 60
sys.argv = ["hunt2.py", NETF, "none", "0"]
exec(open("hunt2.py").read().split('if stage == "core":')[0])
n = crn.Sp; r = np.linalg.matrix_rank(crn.S); kk = L.shape[0]; R = crn.R
Us = [U for U in itertools.combinations(range(n), kk) if abs(np.linalg.det(L[:, list(U)])) > 1e-9]
dl = [int(round(np.linalg.det(L[:, list(U)]))) for U in Us]
ix = {s: i for i, s in enumerate(sp)}
enz = sorted({s.split(":")[0] for s in sp if ":" in s}); cpl = {E: [ix[s] for s in sp if s.startswith(E + ":")] for E in enz}
free = [i for i, s in enumerate(sp) if s not in enz]
p = np.load(fn)
SCALE = float(os.environ.get("SCALE", "0"))
if SCALE:
    p = p.copy(); mask = np.abs(p) >= BND - 1e-6; mask[:k] = False
    p[mask] = np.sign(p[mask]) * SCALE; BND = SCALE
mp.mp.dps = int(os.environ.get("DPS", "60"))
c = lambda v: mp.e ** mp.mpf(float(np.clip(v, -BND, BND)))
J = mp.matrix(crn.ker.tolist()) * mp.matrix([mp.mpf(float(v)) for v in p[:k]])
a = [abs(J[i]) * (1 + c(p[k + i])) for i in range(R)]
f = [(a[i] + J[i]) / 2 for i in range(R)]; b = [(a[i] - J[i]) / 2 for i in range(R)]
x = [mp.mpf(0)] * n; uE = {}
for j, i in enumerate(free): x[i] = c(p[k + R + j])
for j, E in enumerate(enz):
    uE[E] = c(p[k + R + len(free) + j]); x[ix[E]] = sum(x[cc] for cc in cpl[E]) / lam + uE[E]
NUP = crn.nu_p; NUM = crn.nu_m
N = mp.matrix(n, n)
for i in range(n):
    for j in range(n):
        N[i, j] = sum(crn.S[i, q] * (f[q] * NUP[j, q] - b[q] * NUM[j, q]) for q in range(R))
U_, Sv, Vt = mp.svd_r(N); order = sorted(range(n), key=lambda i: Sv[i])[:kk]
Rt = mp.matrix(n, kk)
for cc, i in enumerate(order):
    for s in range(n): Rt[s, cc] = Vt[i, s]
# kappa sign from e_r
V = mp.matrix(null_space(L).tolist()); M = N.copy()
for j in range(n):
    for i in range(n): M[i, j] = N[i, j] / x[j]
er = mp.det(V.T * M * V)
terms = []
for U, d in zip(Us, dl):
    coef = d * mp.det(mp.matrix([[Rt[u, cc] for cc in range(kk)] for u in U]))
    t = coef
    for u in U: t *= x[u]
    terms.append((t, U, coef))
tot = sum(t for t, _, _ in terms); sk = mp.sign(er) * mp.sign(tot) * (-1) ** r
big = max(abs(t) for t, _, _ in terms)
print(f"{NETF} lambda={lam}: value {mp.nstr(sk * tot / sum(abs(t) for t,_,_ in terms), 8)}; e_r sign (stable=+): {int(mp.sign(er) * (-1) ** r)}")
print("enzymes: " + ", ".join(f"{E}: free-excess u/[E] = {mp.nstr(uE[E] / x[ix[E]], 3)}" for E in enz))
print("log10 x:", {s: float(mp.nstr(mp.log10(x[i]), 3)) for i, s in enumerate(sp)})
dom = sorted([tt for tt in terms if abs(tt[0]) > THR * big], key=lambda tt: -abs(tt[0]))
print(f"dominant U-terms ({len(dom)} of {len(terms)}; relative to largest, sign relative to stable):")
if len(dom) >= 2:
    (t1, U1, c1), (t2, U2, c2) = dom[0], dom[1]
    sd = set(U1) ^ set(U2)
    print("   symmetric difference of the two leading U-sets:", [sp[u] for u in sd],
          "   coefficient ratio (complex-term / free-term):", mp.nstr(-(c1 if any(':' in sp[u] for u in set(U1)-set(U2)) else c2) / (c2 if any(':' in sp[u] for u in set(U1)-set(U2)) else c1), 12))
for t, U, coef in dom[:24]:
    print(f"   {mp.nstr(sk * t / big, 6):>12}   U = {[sp[u] for u in U]}")
