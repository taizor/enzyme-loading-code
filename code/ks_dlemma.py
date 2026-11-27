"""DEAD-LEMMA (exact, symbolic, T-free): carriers (mid 7-16) on the dead interval [dlo, dhi] and killers (mid 1-6) on
[lo, hi], with -1 >= dlo >= lo and 1 <= dhi <= hi, W >= 2n - 1, land in [-max(Hd, P1, K4), max(Gd, Q1, K3, K6)]:
 Gd = (n+1)|dlo|, Hd = n + (n+1) dhi, Q1 = n rho hi, K3 = n|lo|, K4 = K6 = n + n hi, P1 = n rho |lo|."""
import sympy as sp, pickle
from ks_ylemma import ent, MID, certify, rho, W, n
import ks_ylemma as Y
a2, b2, c, e = sp.symbols("a2 b2 c e", nonnegative=True)
dlo, dhi, lo, hi = sp.symbols("dlo dhi lo hi")
Y.SUB = {dlo: -1 - c, dhi: 1 + e, lo: -1 - c - a2, hi: 1 + e + b2, W: 2 * n - 1 + Y.s}
Y.a, Y.b = a2, b2      # so nonneg() treats them as variables
_old = Y.nonneg
def nonneg(expr):
    ex = sp.together(expr.subs(Y.SUB)); num, den = sp.fraction(ex)
    num = sp.expand(num.subs(n, 1 + Y.m)); den = sp.expand(den.subs(n, 1 + Y.m))
    def allpos(p):
        fs = [v for v in (a2, b2, c, e, Y.s, Y.m) if p.has(v)]
        return (not fs and p >= 0) or (fs and all(co >= 0 for co in sp.Poly(p, *fs).coeffs()))
    if num == 0: return True
    return (allpos(num) and allpos(den)) or (allpos(-num) and allpos(-den))
Y.nonneg = nonneg
UP = {"Gd": (n + 1) * (-dlo), "Q1": n * rho * hi, "K3": n * (-lo), "K6": n + n * hi}
DN = {"Hd": n + (n + 1) * dhi, "P1": n * rho * (-lo), "K4": n + n * hi, "P8d": rho * (n + dhi)}
open_ = []; used = {}
for k in range(1, 17):
    Ld = MID[k]; ff = ent(Ld, 'f', 'f')
    if ff == 0: continue
    for y in ((lo, hi) if k <= 6 else (dlo, dhi)):
        im = sp.together((ent(Ld, 'f', 'e') + ent(Ld, 'e', 'e') * y) / ff)
        u = certify(im, UP); d = certify(-im, DN); used[(k, str(y))] = (u, d)
        if u is None or d is None: open_.append((k, str(y), u, d))
for kk, v in used.items(): print(kk, v)
print("dead lemma open:", open_)
