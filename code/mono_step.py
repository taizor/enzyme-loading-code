"""One-tier extensions: for each L-word w on tiers 0..L-1 list the (L+1)-words dominating it coefficientwise (append),
and the same for tiers 1..L (prepend).  Usage: mono_step.py L"""
import sys, sympy as sp
from casc_grammar2 import words, ev
L = int(sys.argv[1]); T = L + 1
n = sp.symbols(f"n0:{T}"); m = sp.symbols(f"m0:{T}"); sub = {n[i]: 1 + m[i] for i in range(T)}
nonneg = lambda e: (lambda E: E == 0 or all(c >= 0 for c in sp.Poly(E, *m).coeffs()))(sp.expand(e.subs(sub)))
KT = {w: sp.expand(ev(w, list(n))) for w in words(T)}
for side, ns in (("append", list(n[:L])), ("prepend", list(n[1:]))):
    print("==", side)
    for w2 in words(L):
        K2 = sp.expand(ev(w2, ns))
        dom = [" ".join(w) for w, K in KT.items() if nonneg(K - K2)]
        print(f"  {' '.join(w2):24s} <= {dom[:6]}{' ...' if len(dom) > 6 else ''}  ({len(dom)})")
