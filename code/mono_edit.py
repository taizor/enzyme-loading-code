"""Append side: for each L-word w (tiers 0..L-1) the dominating (L+1)-words that contain w as a subsequence
(one letter inserted, or one letter inserted and one changed), coefficientwise in m with m_L = 0 allowed? (full m)."""
import sys, sympy as sp
from casc_grammar2 import words, ev
L = int(sys.argv[1]); T = L + 1
n = sp.symbols(f"n0:{T}"); m = sp.symbols(f"m0:{T}"); sub = {n[i]: 1 + m[i] for i in range(T)}
nonneg = lambda e: (lambda E: E == 0 or all(c >= 0 for c in sp.Poly(E, *m).coeffs()))(sp.expand(e.subs(sub)))
KT = {w: sp.expand(ev(w, list(n))) for w in words(T)}
def ins(w, w2):  # w2 obtained from w by inserting one letter
    return any(w2[:i] + w2[i + 1:] == w for i in range(len(w2)))
for w in words(L):
    K = sp.expand(ev(w, list(n[:L])))
    dom = [w2 for w2, K2 in KT.items() if nonneg(K2 - K)]
    near = [" ".join(w2) for w2 in dom if ins(w, w2)]
    print(f"{' '.join(w):22s} insert-dominators: {near}", flush=True)
