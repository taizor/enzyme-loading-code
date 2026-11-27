"""T = 6: every grammar word that is never the unique maximum is dominated coefficientwise (in m = n - 1) by a critical
word, or by the reversed quadratic (Q6(K_w) <= 0 coefficientwise, i.e. -Q6(K_w(1+m)) has nonnegative coefficients)."""
import sympy as sp
from casc_grammar2 import words, ev
T = 6; n = sp.symbols("n0:6"); m = sp.symbols("m0:6"); W = sp.Symbol("W"); sub = {n[i]: 1 + m[i] for i in range(T)}
CRIT = ["f d g m g m", "g m f d g m", "g m g m f d", "g m g f0 d m", "g f0 d m g m", "f f d m g m", "f g m f d m", "f g m g f0 d", "f g f0 d g m"]
K = {" ".join(w): sp.expand(ev(w, list(n))) for w in words(T)}
Krev = K["d m g m g m"]; Q = sp.expand((W - Krev) * (W - n[0] + 1) - n[0]**2 * sp.prod([n[t] + 1 for t in range(1, T)]))
nonneg = lambda e: all(c >= 0 for c in sp.Poly(sp.expand(e.subs(sub)), *m).coeffs()) if sp.expand(e) != 0 else True
for w in K:
    if w in CRIT: continue
    dom = [c for c in CRIT if nonneg(K[c] - K[w])]
    q = nonneg(-Q.subs(W, K[w]))
    print(f"{w:16s} dominated by {dom[:3]}{' ...' if len(dom) > 3 else ''}; Q6(K_w) <= 0: {q}")
