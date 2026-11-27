"""Independent check of the two KS mechanisms with the explicit kernel (no universal formulas): positions at the limit
vertex (tier A forward or reversed, every B step along d_A, complexes at the stated segment ends), concentrations
x = exp(tau * weight) (target species weight 50/49/48, every other species and free-enzyme part -1), free enzymes
[E] = u_E + W * sum of E's complexes, and the sign of det(L X Theta) at W = 0.98 W* and 1.02 W*
(stable sign <=> det > 0).  50-digit arithmetic.  Usage: ks_mech_check.py nA nB"""
import sys, numpy as np, mpmath as mp
from ks_pos import network
from famlaws import build_ext
mp.mp.dps = 60
nA, nB = int(sys.argv[1]), int(sys.argv[2]); conv, A, B = network(nA, nB); crn, sp = build_ext(conv); At = A[-1]
aP, aK = nB * (nA + 2) - 1, nA * (nB + 2) - 1
def theta_at(Afwd, sp, KBend=False):
    e = [mp.matrix([1 if i == j else 0 for j in range(5)]) for i in range(5)]
    th, d1, d2, uA, uB = e; zK, zF1, zF2 = th, th - d1, th - d2
    a = [mp.mpf(i if Afwd else -i) for i in range(nA + 1)]
    R = {"K": zK, "F1": zF1, "F2": zF2}
    for i in range(nA + 1): R[A[i]] = -zK + uA + a[i] * d1
    for i in range(nA):                       # K:A_i at the start of its rung, F1:A_{i+1} at its own form A_{i+1}
        R[f"K:A{i}"] = uA + a[i] * d1; R[f"F1:A{i+1}"] = uA + (a[i + 1] - 1) * d1
    zAt = R[At]; dK, dA = d2, zAt - zF2
    y = [(0, k) for k in range(nB + 1)]
    for k in range(nB + 1): R[f"B{k}"] = -zK + uB + y[k][0] * dK + y[k][1] * dA
    for k in range(nB):                       # K:B_k at y_k, At:B_k at y_{k+1}, F2:B_{k+1} at y_{k+1}
        yk = y[k + 1] if KBend else y[k]
        R[f"K:B{k}"] = uB + yk[0] * dK + yk[1] * dA
        R[f"{At}:B{k}"] = zAt - zK + uB + y[k + 1][0] * dK + y[k + 1][1] * dA
        R[f"F2:B{k+1}"] = zF2 - zK + uB + y[k + 1][0] * dK + y[k + 1][1] * dA
    return mp.matrix([[R[s][j] for j in range(5)] for s in sp])
L = mp.matrix(5, len(sp))
for j, s in enumerate(sp):
    parts = s.split(":")
    if "K" in parts: L[0, j] += 1
    if "F1" in parts: L[1, j] += 1
    if "F2" in parts: L[2, j] += 1
    L[3, j] += sum(1 for t in parts if t in A); L[4, j] += sum(1 for t in parts if t in B)
MECH = {"aP": ((False, True), {"u_F1": 50, "K:A0": 48, "B0": 50, f"K:B{nB-1}": 49, f"F2:B{nB}": 49}, aP),
        "aK": ((True, False), {"u_F2": 50, "A0": 50, f"F1:A{nA}": 49, "K:B0": 48, f"{At}:B{nB-1}": 49}, aK)}
# aP target K:A at p = nA with kappa = 0 (A reversed): with a_i = -i, K:A_0 sits at a_0 = 0 and kappa = -nA; shift-invariant.
enz = {"K": "K", "F1": "F1", "F2": "F2", "At": At}
for name, (Afwd, wt, Wc) in MECH.items():
    Th = theta_at(Afwd[0], sp, Afwd[1])
    for tau in (6, 10):
        out = []
        for fac in (mp.mpf("0.98"), mp.mpf("1.02")):
            Wv = fac * Wc; x = {}
            for s in sp:
                if s in enz.values(): continue
                x[s] = mp.e ** (tau * wt.get(s, -1))
            for e, nm in enz.items():
                cpl = [s for s in sp if s.startswith(nm + ":")]
                x[nm] = mp.e ** (tau * wt.get(f"u_{e}", -1)) + Wv * sum(x[c] for c in cpl)
            X = mp.diag([x[s] for s in sp]); d = mp.det(L * X * Th)
            out.append(f"W = {float(fac):.2f} W*: det sign {int(mp.sign(d)):+d}")
        print(f"KS({nA},{nB}) {name} (W* = {Wc}), tau {tau}: " + "; ".join(out), flush=True)
