"""Closed form of the critical target coefficient (Conjecture 34), checked symbolically against kshare_univ.symbolic.
L = T - 1 (last tier, two routes: complexes c0L (route T_{L-1}) and c1L (K)), d = c0L - c1L (two coordinates d0, d1);
g_t = c0t_0 - kappa_t + 1 on every tier t not in {i, L} (route-0 complex, one coordinate).
 with sg = (-1)^(T+1):
 odd family (i < L):   F = W + 1 - d1 + sg (kappa_i - x_i) prod g_t (1 + d0)
 even family (i < L):  F = (W + 1)(W + 1 + B - sg A prod g_t (1 + d0)) - d1 (W + 1 + B),  A = x_i - kappa_i,  B = x_i - f_i
Usage: ks34_closed.py Tmax"""
import sys, sympy as sp
import kshare_univ as U
from kshare_probe import target
W = sp.Symbol("W"); Y = lambda s: sp.Symbol(s)
for T in range(int(sys.argv[2]) if len(sys.argv) > 2 else 2, int(sys.argv[1]) + 1):
    L = T - 1; S = {0, L}; Sx = U.setup(T, S)
    for fam in ("odd", "even"):
        for i in range(L):
            mono, _ = target(T, S, Sx, i, fam)
            e = sp.expand(sp.sympify(str(U.symbolic(Sx, mono, U.Rows(Sx)))))
            g = sp.prod([Y(f"c0{t}_1_0") - Y(f"k{t}_0") + 1 for t in range(L) if t != i])
            d0 = Y(f"c0{L}_1_0") - Y(f"c1{L}_1_0"); d1 = Y(f"c0{L}_1_1") - Y(f"c1{L}_1_1")
            x, k = Y(f"x{i}_1_0"), Y(f"k{i}_0")
            sg = (-1) ** (T + 1)
            if fam == "odd": F = W + 1 - d1 + sg * (k - x) * g * (1 + d0)
            else:
                f = Y(f"f{i}_1_0"); A, B = x - k, x - f
                F = (W + 1) * (W + 1 + B - sg * A * g * (1 + d0)) - d1 * (W + 1 + B)
            print(f"T = {T}, i = {i}, {fam}: closed form exact: {sp.expand(e - F) == 0}  ({len(sp.Add.make_args(e))} terms)", flush=True)
