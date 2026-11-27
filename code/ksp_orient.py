"""Stable-sign orientation only (part (2) of kshare_check.py), no formula sum.  Usage: KS_PH=.. ksp_orient.py formulas.pkl ns"""

import sys, itertools, pickle, numpy as np, mpmath as mp, symengine as se, sympy as sp
from famlaws import build_ext
import kshare as KS
from kshare_univ import setup, symbolic, Rows
d = pickle.load(open(sys.argv[1], "rb")); T, S = d["T"], set(d["S"]); ns = [int(x) for x in sys.argv[2].split(",")]
Sx = setup(T, S)
net = KS.network(ns, S); crn, sp_ = build_ext(net["conv"]); Sm = crn.nu_m - crn.nu_p
rng = np.random.default_rng(3); f, b = KS.rates(net, rng); Y, C = KS.positions(net, f, b); Th = KS.theta(net, Y, C, sp_)
names = KS.coords(net); li = {n: i for i, n in enumerate(names)}
# law matrix in the same coordinate order as kshare_univ (enzymes then U_t)
L = np.zeros((len(names), len(sp_))); fam = {s: t for t in range(T) for s in net["X"][t]}
enzname = {k: net["name"](k) for k in net["enz"]}
for j, s in enumerate(sp_):
    for part in s.split(":"):
        if part in fam: L[li[f"U{fam[part]}"], j] += 1
        for k, nm in enzname.items():
            if part == nm: L[li[f"z_{k}"], j] += 1
enzs = net["enz"] + [f"T{t}" for t in range(T - 1)]; ENZS = enzs
mp.mp.dps = 50; r = np.linalg.matrix_rank(Sm); agree = {1: 0, -1: 0}
for _ in range(15):
    f2, b2 = KS.rates(net, rng); Y2, C2 = KS.positions(net, f2, b2); Th2 = KS.theta(net, Y2, C2, sp_)
    Kt = f2[:, None] * crn.nu_p.T - b2[:, None] * crn.nu_m.T; xx = np.exp(rng.normal(0, 2, len(sp_)))
    ev = sorted(mp.eig(mp.matrix((Sm @ Kt) / xx[None, :]), left=False, right=False), key=lambda z: -abs(z))[:r]
    pr = mp.mpf(1)
    for z in ev: pr *= z
    agree[int(np.sign(np.linalg.det(L @ np.diag(xx) @ Th2))) * int(mp.sign(mp.re(pr))) * (-1) ** r] += 1
ref = symbolic(Sx, tuple(("u", e) for e in ENZS) + (("X", T - 1, 1),), Rows(Sx))
print(f"(2) sign(det) * stable sign over random states: {agree}; reference coefficient {ref}", flush=True)
