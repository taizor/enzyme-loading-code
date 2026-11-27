"""T = 6: the 11 chain hull values not settled by a single word (casc_T6_chain_chainsafe.pkl) are monic quadratics in W.
Write g = Q6 + r with r linear in W.  Since Q6(K_rev) = -C6 < 0 (C6 = n0^2 prod_{t>=1}(n_t+1)), the largest root R6 of Q6
exceeds K_rev = K_{d m g m g m}; so if r(K_rev(1+m) + t, 1+m) has nonnegative coefficients, then g >= Q6 >= 0 for W >= R6,
i.e. g never pushes the threshold beyond R6.  Exact (sympy, integer coefficients)."""
import pickle, sympy as sp
from casc_grammar2 import ev
W_, rest, cnt = pickle.load(open("casc_T6_chain_chainsafe.pkl", "rb"))
n = sp.symbols("n0:6"); m = sp.symbols("m0:6"); t = sp.Symbol("t"); W = sp.Symbol("W")
loc = {f"n{i}": n[i] for i in range(6)}; loc["W"] = W; sub = {n[i]: 1 + m[i] for i in range(6)}
Krev = sp.expand(ev(("d", "m", "g", "m", "g", "m"), list(n))); C = n[0]**2 * sp.prod([n[i] + 1 for i in range(1, 6)])
Q = sp.expand((W - Krev) * (W - n[0] + 1) - C)
ok = 0
for k in rest:
    g = sp.expand(sp.sympify(k, locals=loc)); P = sp.Poly(g, W)
    assert P.degree() == 2 and P.LC() == 1
    r = sp.expand(g - Q); assert sp.Poly(r, W).degree() <= 1
    e = sp.expand(r.subs(W, Krev + t).subs(sub))
    good = e == 0 or all(c >= 0 for c in sp.Poly(e, *m, t).coeffs()); ok += good
    print("r = g - Q6 >= 0 on W >= K_rev (coefficientwise):", good, "  r =", str(sp.factor(r))[:120])
print(f"{ok} of {len(rest)} settled by Q6")
