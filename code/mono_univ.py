"""For each L, the (L+1)-words that dominate ALL L-words (append side / prepend side), coefficientwise in m = n - 1."""
import sys, sympy as sp
from casc_grammar2 import words, ev
for L in range(2, int(sys.argv[1]) + 1):
    T = L + 1
    n = sp.symbols(f"n0:{T}"); m = sp.symbols(f"m0:{T}"); sub = {n[i]: 1 + m[i] for i in range(T)}
    nonneg = lambda e: (lambda E: E == 0 or all(c >= 0 for c in sp.Poly(E, *m).coeffs()))(sp.expand(e.subs(sub)))
    KT = {w: sp.expand(ev(w, list(n))) for w in words(T)}
    for side, ns in (("append", list(n[:L])), ("prepend", list(n[1:]))):
        K2s = [sp.expand(ev(w2, ns)) for w2 in words(L)]
        univ = [" ".join(w) for w, K in KT.items() if all(nonneg(K - k) for k in K2s)]
        print(L, side, len(K2s), univ, flush=True)
