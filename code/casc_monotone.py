"""Monotonicity of the conjectured thresholds under restriction to a sub-path: for every proper range [a, b] of tiers,
W*_L(n_a..n_b) <= W*_T(n), checked coefficientwise in m = n - 1:  every L-word w' is below some T-word w (K_w - K_w'
has nonnegative coefficients), and for even L the reversed quadratic Q_L(sub) is nonnegative at K_w + t for some T-word w
(then R_L(sub) <= K_w).  Usage: casc_monotone.py T"""
import sys, sympy as sp
from casc_grammar2 import words, ev
T = int(sys.argv[1]); n = sp.symbols(f"n0:{T}"); m = sp.symbols(f"m0:{T}"); t = sp.Symbol("t"); W = sp.Symbol("W")
sub = {n[i]: 1 + m[i] for i in range(T)}
nonneg = lambda e: (lambda E: E == 0 or all(c >= 0 for c in sp.Poly(E, *m, t).coeffs()))(sp.expand(e.subs(sub)))
KT = [sp.expand(ev(w, list(n))) for w in words(T)]
bad = 0; tot = 0
for a in range(T):
    for b in range(a, T):
        L = b - a + 1
        if L == T: continue
        ns = list(n[a:b + 1])
        for w2 in words(L):
            K2 = sp.expand(ev(w2, ns)); tot += 1
            if not any(nonneg(K - K2) for K in KT): bad += 1; print("  word not dominated:", a, b, " ".join(w2))
        if L % 2 == 0:
            Kr = sp.expand(ev(("d", "m") + ("g", "m") * ((L - 2) // 2), ns)); C = ns[0] ** 2 * sp.prod([x + 1 for x in ns[1:]])
            Q = sp.expand((W - Kr) * (W - ns[0] + 1) - C); tot += 1
            if not any(nonneg(Q.subs(W, K + t)) for K in KT): bad += 1; print("  R_L not dominated:", a, b)
print(f"T = {T}: {tot} sub-path forms, {bad} not dominated coefficientwise")
