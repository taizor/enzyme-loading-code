"""Lemma 82 check (symbolic): with x = A_L = (n_L+1)(W+2) - 1, z = W + 1,
 beta_0 = (n_0+1) x + n_0 z,  beta_t = (n_t+1) beta_{t-1} + n_t (x if t odd else z),
 R_t - n_t M_t (beta_{t-1} + (x if t odd else z))  ==  Q_t(W) = (W+1)^2 - beta_t^form (W+2) + delta_t   (forms of ksp_rule.py)
for 1 <= t <= L-2.  Usage: ksp_xpart_sym.py Tmin Tmax"""
import sys, sympy as sp
from ksp_rule import all_forms
W = sp.Symbol("W")
for T in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    L = T - 1; ns = sp.symbols(f"n0:{T}"); x = (ns[L] + 1) * (W + 2) - 1; z = W + 1
    pr = lambda a, b: sp.prod([ns[u] + 1 for u in range(a, b + 1)]) if a <= b else sp.Integer(1)
    M = lambda i: pr(i + 1, L - 1); P = lambda k: pr(k, L)
    F = all_forms(list(ns)); beta = (ns[0] + 1) * x + ns[0] * z; bad = 0
    for t in range(1, L - 1):
        cst = x if t % 2 == 1 else z
        R = (W + 1) ** 2 - (W + 2) * sum(ns[j] * (P(j + 1) if (j - (L - 1)) % 2 == 0 else M(j)) for j in range(t + 1, L)) + M(t) - 1
        lhs = R - ns[t] * M(t) * (beta + cst); bf, df = F[t]
        if sp.expand(lhs - ((W + 1) ** 2 - bf * (W + 2) + df)) != 0: bad += 1
        beta = (ns[t] + 1) * beta + ns[t] * cst
    print(f"T = {T}: identity for t = 1..{L-2}: failures {bad}", flush=True)
