"""Lower bounds on the forms used by the box lemma (symbolic per T, nonnegative coefficients in m_t = n_t - 1;
a quadratic form is bounded below by Kp - 1, valid since c = Kp - n_i A_i >= 0):
  K_i >= 2 n_i (n_{i+1}+1) - 1 (1 <= i <= L-1);  K_{i+1} >= 4 n_{i+1} (n_i+1) - 1 (1 <= i <= L-2);
  K_L >= 2 n_L (n_{L-1}+1) - 1;  K_1 >= 2 n_0 + 2 n_1 - 1;  max K >= 2 n_t (via K_t for t >= 1, K_1 for t = 0).
Usage: ks_form_bounds.py Tmax"""
import sys, sympy as sp
from ks_form_mono import forms_sym, nonneg
for T in range(3, int(sys.argv[1]) + 1):
    ns = sp.symbols(f"n0:{T}"); ms = sp.symbols(f"m0:{T}"); sub = {ns[k]: 1 + ms[k] for k in range(T)}; L = T - 1
    F = forms_sym(list(ns)); low = lambda i: F[i][1] if F[i][0] == "lin" else F[i][1] - 1
    bad = []
    for i in range(1, L):
        if not nonneg(low(i) - (2 * ns[i] * (ns[i + 1] + 1) - 1), ms, sub): bad.append(("a", i))
    for i in range(1, L - 1):
        if not nonneg(low(i + 1) - (4 * ns[i + 1] * (ns[i] + 1) - 1), ms, sub): bad.append(("b", i))
    if not nonneg(low(L) - (2 * ns[L] * (ns[L - 1] + 1) - 1), ms, sub): bad.append("c")
    if not nonneg(low(1) - (2 * ns[0] + 2 * ns[1] - 1), ms, sub): bad.append("d")
    for i in range(1, T):
        if not nonneg(low(i) - 2 * ns[i], ms, sub): bad.append(("e", i))
    if not nonneg(low(1) - 2 * ns[0], ms, sub): bad.append("e0")
    for kind, Kp, c in F:
        if kind == "quad" and not nonneg(c, ms, sub): bad.append("c<0")
    print(f"T = {T}: open {bad}", flush=True)
