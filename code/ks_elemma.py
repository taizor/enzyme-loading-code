"""ENTERED-INTERVAL LEMMA (exact, symbolic, T-free).  E = f/e ratios of words in which K was entered and only carriers
followed (the words whose last letter 3 or 4 gives the pure f/e rays of the alive part).  With Y = [lo, hi] (all words),
lo <= elo <= -1 <= 1 <= ehi <= hi (enlarge E and Y to meet this; conservative), W >= 2n - 1, the next E lies in
   [ -max(n + (n+1) ehi [H on E], rho (n|lo| - 1) [17 at lo], n - 1 + n hi [24 at hi], rho (n + ehi) [8 on E]),
      max((n+1)|elo| [G on E], rho (1 + n hi) [17 at hi], 1 + n|lo| [23 at lo], n + 1 + n hi [26 at hi]) ],
and each candidate is a letter image, so these are the exact ends; all are nonincreasing in W."""
import sympy as sp
from ks_ylemma import ent, MID, certify, rho, W, n
import ks_ylemma as Y
a2, b2, c, e = sp.symbols("a2 b2 c e", nonnegative=True)
elo, ehi, lo, hi = sp.symbols("elo ehi lo hi")
Y.SUB = {elo: -1 - c, ehi: 1 + e, lo: -1 - c - a2, hi: 1 + e + b2, W: 2 * n - 1 + Y.s}   # elo <= -1, ehi >= 1, E inside Y (no margin)
def nonneg(expr):
    ex = sp.together(expr.subs(Y.SUB)); num, den = sp.fraction(ex)
    num = sp.expand(num.subs(n, 1 + Y.m)); den = sp.expand(den.subs(n, 1 + Y.m))
    def allpos(p):
        fs = [v for v in (a2, b2, c, e, Y.s, Y.m) if p.has(v)]
        return (not fs and p >= 0) or (bool(fs) and all(co >= 0 for co in sp.Poly(p, *fs).coeffs()))
    if num == 0: return True
    return (allpos(num) and allpos(den)) or (allpos(-num) and allpos(-den))
Y.nonneg = nonneg
UP = {"G_E": (n + 1) * (-elo), "E17": rho * (1 + n * hi), "E23": 1 + n * (-lo), "E26": n + 1 + n * hi}
DN = {"H_E": n + (n + 1) * ehi, "P17": rho * (n * (-lo) - 1), "E24": n - 1 + n * hi, "P8_E": rho * (n + ehi)}
open_ = []
for k in range(7, 27):
    Ld = MID[k]; ff = ent(Ld, 'f', 'f')
    for y in ((lo, hi) if k >= 17 else (elo, ehi)):
        im = sp.together((ent(Ld, 'f', 'e') + ent(Ld, 'e', 'e') * y) / ff)
        u = certify(im, UP); d = certify(-im, DN)
        if u is None or d is None: open_.append((k, str(y), u, d))
print("entered-interval lemma open:", open_)
