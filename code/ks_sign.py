"""Stable-sign orientation for KS: sign(det L X Theta) * (stable sign of the true Jacobian, 50 digits) over random states,
and the sign of the reference coefficient (u_K u_F1 u_F2 u_At * free B form).  Usage: ks_sign.py nu nd"""
import sys, numpy as np, mpmath as mp, symengine as se
from ks_pos import network, rates
from ks_pos2 import positions, theta
from famlaws import build_ext
import ks_univ as U
mp.mp.dps = 50
nu, nd = int(sys.argv[1]), int(sys.argv[2]); conv, A, B = network(nu, nd); crn, sp = build_ext(conv)
S = crn.nu_m - crn.nu_p; r = np.linalg.matrix_rank(S); N = len(sp)
L = np.zeros((5, N))
for j, s in enumerate(sp):
    parts = s.split(":")
    if "K" in parts: L[0, j] += 1
    if "F1" in parts: L[1, j] += 1
    if "F2" in parts: L[2, j] += 1
    L[3, j] += sum(1 for t in parts if t in A); L[4, j] += sum(1 for t in parts if t in B)
rng = np.random.default_rng(2); agree = {1: 0, -1: 0}
for t in range(30):
    f, b = rates(conv, nu, nd, rng); a, y, cp = positions(conv, nu, nd, f, b); Th = theta(nu, nd, sp, a, y, cp)
    Kt = f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T
    x = np.exp(rng.normal(0, 2, N)); Jm = mp.matrix((S @ Kt) / x[None, :])
    ev = sorted(mp.eig(Jm, left=False, right=False), key=lambda z: -abs(z))[:r]
    pr = mp.mpf(1)
    for z in ev: pr *= z
    sgn = int(mp.sign(mp.re(pr))) * (-1) ** r
    agree[int(np.sign(np.linalg.det(L @ np.diag(x) @ Th))) * sgn] += 1
ref = U.coefficient((("u", "K"), ("u", "F1"), ("u", "F2"), ("u", "At"), ("XB", 1)))
print(f"KS({nu},{nd}): sign(det L X Theta) * stable sign: {agree}; reference coefficient = {ref}")
