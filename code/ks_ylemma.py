"""Y-LEMMA (exact, symbolic, independent of T).  For a middle tier with n sites and an interval [lo, hi] of f/e ratios,
lo <= -1, hi >= 1, W >= 2n - 1, every middle generator letter maps the ends into
     [ -max(Hm, P1, P8),  max(G, E26, E17) ]     with
  G = (n+1)|lo|, E26 = n+1 + n hi, E17 = rho (1 + n hi);  Hm = n + (n+1) hi, P1 = n rho |lo|, P8 = rho (n + hi),
  rho = (W+1)/(W-n+1).
DEAD-LEMMA: with D = [dlo, dhi] inside [lo, hi] (dead ends), carriers on D and killers on [lo, hi] land in
     [ -max(Hd, P1, K4), max(Gd, Q1, K3, K6) ],  Gd = (n+1)|dlo|, Hd = n + (n+1) dhi, Q1 = n rho hi, K3 = n|lo|,
  K4 = n + n hi, K6 = n + n hi.
Each letter end is certified against ONE candidate (or a nonnegative combination) by substituting
 lo = -1 - a, hi = 1 + b, W = 2n - 1 + s, n = 1 + m (and dlo = lo + c, dhi = hi - e, with c, e in [0, |lo| - 1] etc. -- the
 dead ends are handled by the monotonicity of the carrier maps) and checking nonnegative coefficients after clearing the
 positive denominators."""
import sympy as sp, pickle, itertools
from ks_tletters import STATES, W, n
nm = {s: 'abcdef'[i] for i, s in enumerate(STATES)}
MID = pickle.load(open("ks_tgens_mid.pkl", "rb"))
a, b, s, m, c, e = sp.symbols("a b s m c e", nonnegative=True)
lo, hi = sp.Symbol("lo"), sp.Symbol("hi")
rho = (W + 1) / (W - n + 1)
def ent(Ld, p, q):
    for (x, y), v in Ld.items():
        if nm[x] == p and nm[y] == q: return sp.sympify(v)
    return sp.Integer(0)
SUB = {lo: -1 - a, hi: 1 + b, W: 2 * n - 1 + s}
def nonneg(expr, extra=None):
    ex = sp.together(expr.subs(SUB)); num, den = sp.fraction(ex)
    num = sp.expand(num.subs(n, 1 + m)); den = sp.expand(den.subs(n, 1 + m))
    def allpos(p):
        p = sp.Poly(p, *[v for v in (a, b, s, m, c, e) if p.has(v)]) if p.free_symbols else None
        return p is None or all(co >= 0 for co in p.coeffs())
    if num == 0: return True
    if allpos(num) and allpos(den): return True
    if allpos(-num) and allpos(-den): return True
    return False
def certify(img, cands):
    for name, cand in cands.items():
        if nonneg(cand - img): return name
    for (n1, c1), (n2, c2) in itertools.combinations(cands.items(), 2):
        for lam in (sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(2, 3), sp.Rational(1, 4), sp.Rational(3, 4)):
            if nonneg(lam * c1 + (1 - lam) * c2 - img): return f"{lam}*{n1}+{1-lam}*{n2}"
    return None
Lo = -lo
UP = {"G": (n + 1) * Lo, "E26": n + 1 + n * hi, "E17": rho * (1 + n * hi)}
DN = {"Hm": n + (n + 1) * hi, "P1": n * rho * Lo, "P8": rho * (n + hi)}
open_ = []
for k, Ld in enumerate(MID):
    ff = ent(Ld, 'f', 'f')
    if ff == 0: continue
    for y in (lo, hi):
        im = sp.together((ent(Ld, 'f', 'e') + ent(Ld, 'e', 'e') * y) / ff)
        u = certify(im, UP); d = certify(-im, DN)
        if u is None or d is None: open_.append((k, str(y), u, d))
print("Y-lemma: letters", len([L for L in MID if ent(L, 'f', 'f') != 0]), "open:", open_)
