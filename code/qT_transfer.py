"""Doubly reversed quadratic Q_T for even T from the 4-state transfer: target X0 . KX0 . KX_1 .. KX_{T-2} . (KX, PX)_{T-1}
(word d m (g m)^k), searched over tier-0 corners, middle signs and last-tier corners for a vertex whose coefficient is a
positive constant times Q_T(W) = (W - K_dm(gm)^k)(W - n0 + 1) - n0^2 prod_{t>=1}(n_t + 1).  Usage: qT_transfer.py Tmax"""
import sys, itertools, sympy as sp
from casc_grammar2 import ev
from chain_transfer4 import A
W = sp.Symbol("W")
sys.argv = [sys.argv[0]] + sys.argv[1:]
Tmax = int(sys.argv[1])
for T in range(2, Tmax + 1, 2):
    n = sp.symbols(f"n0:{T}")
    Kr = sp.expand(ev(("d", "m") + ("g", "m") * ((T - 2) // 2), list(n)))
    Q = sp.expand((W - Kr) * (W - n[0] + 1) - n[0] ** 2 * sp.prod([n[t] + 1 for t in range(1, T)]))
    hit = None
    for x0, p0, k0 in itertools.product((0, n[0]), repeat=3):
        a, b = x0 - k0, p0 - k0
        l = sp.Matrix([[W - a + b + 1, -a * (W + 1), 0, 0]])
        for sg in itertools.product((1, -1), repeat=T - 2):
            v = l
            for t, s in enumerate(sg, 1): v = v * A("KX", s * n[t])
            for p, q in itertools.product((0, n[T - 1]), (-1, n[T - 1] - 1)):
                d_ = p - q; g = sp.expand((v * sp.Matrix([W + d_, d_, d_, W + d_]))[0])
                r = sp.cancel(g / Q)
                if r.is_number and r > 0: hit = ((x0, p0, k0), sg, (p, q), r); break
            if hit: break
        if hit: break
    print(f"T = {T}: " + (f"tier-0 (x0, p0, kappa0) = {hit[0]}, middle signs {hit[1]}, last (p, q) = {hit[2]}: coefficient = {hit[3]} * Q_T" if hit else "not found"), flush=True)
