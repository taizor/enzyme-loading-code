"""Open tight-chain values (tight_T{T}_rest.pkl, even T) against the doubly reversed quadratic
   Q_T(W) = (W - K_rev)(W - n0 + 1) - n0^2 prod_{t>=1}(n_t + 1),   K_rev = word d m (g m)^k   (casc_reversed.py).
Test: g - Q_T has W-degree <= 1 and, at W = K_rev + t, n = 1 + m, only nonnegative coefficients; then g >= Q_T >= 0 for
W >= R_T (largest root of Q_T; R_T > K_rev because Q_T(K_rev) < 0).  Usage: python3 tight_rest.py T"""
import sys, pickle, sympy as sp, flint
from casc_grammar2 import ev
T = int(sys.argv[1]); R = pickle.load(open(f"tight_T{T}_rest.pkl", "rb"))
m = sp.symbols(f"m0:{T}"); W = sp.Symbol("W"); t = sp.Symbol("t"); n = [1 + x for x in m]
Krev = sp.expand(ev(("d", "m") + ("g", "m") * ((T - 2) // 2), n))
prod = 1
for k in range(1, T): prod *= n[k] + 1
Q = sp.expand((W - Krev) * (W - n[0] + 1) - n[0] ** 2 * prod)
print(f"T = {T}: {len(R)} open values; Q_T(K_rev) = {sp.factor(Q.subs(W, Krev))}")
ok = 0
for s in R:
    g = sp.expand(sp.sympify(s, locals={f"m{i}": m[i] for i in range(T)} | {"W": W}))
    d = sp.expand(g - Q)
    deg = sp.Poly(d, W).degree() if d != 0 else -1
    if deg <= 1:
        h = sp.Poly(sp.expand(d.subs(W, Krev + t)), *m, t)
        good = all(c >= 0 for c in h.coeffs())
    else: good = False
    ok += good
    print(f"  g - Q_T: W-degree {deg}, nonnegative at W = K_rev + t: {good}")
print(f"settled by Q_T: {ok}/{len(R)}")
