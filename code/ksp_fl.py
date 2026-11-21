"""python-flint helpers for the class that rises at L-2: tails as fmpz_mpoly in (a, b, c, W), the substitution
a = 1 + A, b = 1 + B, c = 1 + C, W = W0(a, b, c) - 1 + w, and the coefficient test (all coefficients of one sign).
Usage: import ksp_fl as F;  F.load() -> list of (names, kinds, [9 polys]) (cached in ksp_alltails2_fl.pkl)."""
import os, pickle, flint
CTX = flint.fmpz_mpoly_ctx.get(("a", "b", "c", "W"), "lex")
CT2 = flint.fmpz_mpoly_ctx.get(("A", "B", "C", "w"), "lex")
a, b, c, W = CTX.gens(); A_, B_, C_, w_ = CT2.gens()
def from_sympy(e):
    import sympy as sp
    sa, sb, sc, sW = sp.symbols("a b c W")
    if e == 0: return CTX.from_dict({})
    return CTX.from_dict({tuple(int(v) for v in m): int(k) for m, k in sp.Poly(e, sa, sb, sc, sW).terms()})
def load():
    if os.path.exists("ksp_alltails2_fl.pkl"):
        raw = pickle.load(open("ksp_alltails2_fl.pkl", "rb"))
    else:
        raw = [(nm, kd, [from_sympy(e).to_dict() for e in r]) for nm, kd, r in pickle.load(open("ksp_alltails2.pkl", "rb"))["tails"]]
        pickle.dump(raw, open("ksp_alltails2_fl.pkl", "wb"))
    return [(nm, kd, [CTX.from_dict(d) for d in r]) for nm, kd, r in raw]
def domain(W0):
    """substitution map for W = W0(a,b,c) - 1 + w, W0 a polynomial in CTX (in a, b, c only)"""
    aa, bb, cc = 1 + A_, 1 + B_, 1 + C_
    WW = W0.compose(aa, bb, cc, CT2.from_dict({}), ctx=CT2) - 1 + w_
    return (aa, bb, cc, WW)
def sub(p, D): return p.compose(*D, ctx=CT2)
def sgn(p, D):
    q = sub(p, D)
    if q.is_zero(): return 0
    cs = q.coeffs()
    return 1 if all(v > 0 for v in cs) else -1 if all(v < 0 for v in cs) else None
def pos(p, D): return sgn(p, D) in (0, 1)
def domain_split(z0, split=None):
    """like domain(z0), with one variable restricted: split = (index 0/1/2 for a/b/c, 'eq' or 'ge', k):
    'eq': that variable equals k;  'ge': that variable = k + its shift variable."""
    base = [1 + A_, 1 + B_, 1 + C_]; zero = CT2.from_dict({})
    if split is not None:
        i, kind, k = split; base[i] = (zero + k) if kind == "eq" else (k + [A_, B_, C_][i])
    aa, bb, cc = base
    WW = z0.compose(aa, bb, cc, zero, ctx=CT2) - 1 + w_
    return (aa, bb, cc, WW)
def pos_sproc(P, s, D, deg=3):
    """certificate that P >= 0 on {s >= 0} within the domain D: P - mu s has all coefficients >= 0 after the substitution,
    for some mu = sum lam_j m_j with lam_j >= 0 and m_j the monomials of degree <= deg in (A, B, C, w) (LP).  Returns
    the list of (monomial exponents, lam) or None.  (P = (P - mu s) + mu s, and mu >= 0, s >= 0 on the region.)"""
    import itertools
    import numpy as np
    from scipy.optimize import linprog
    q = sub(P, D); t = sub(s, D)
    if not q.is_zero() and all(v > 0 for v in q.coeffs()): return []
    mons = [e for e in itertools.product(range(deg + 1), repeat=4) if sum(e) <= deg]
    cols = []
    for e in mons:
        m = CT2.from_dict({e: 1}); cols.append((m * t).to_dict())
    qd = q.to_dict(); keys = sorted(set(qd) | {k for c in cols for k in c})
    idx = {k: i for i, k in enumerate(keys)}
    Aub = np.zeros((len(keys), len(mons))); bub = np.zeros(len(keys))
    for j, cdict in enumerate(cols):
        for k, v in cdict.items(): Aub[idx[k], j] = float(v)
    for k, v in qd.items(): bub[idx[k]] = float(v)
    # need q - sum lam_j col_j >= 0  <=>  sum lam_j col_j <= q
    res = linprog(np.zeros(len(mons)), A_ub=Aub, b_ub=bub, bounds=[(0, None)] * len(mons), method="highs")
    if res.status != 0: return None
    # verify exactly with rational lambdas (rounded), keeping only the support
    from fractions import Fraction
    lam = [Fraction(x).limit_denominator(10 ** 6) if x > 1e-12 else Fraction(0) for x in res.x]
    den = 1
    for l in lam: den = den * l.denominator // __import__("math").gcd(den, l.denominator)
    mu = CT2.from_dict({e: int(l * den) for e, l in zip(mons, lam) if l != 0}) if any(lam) else CT2.from_dict({})
    rest = q * den - mu * t
    if rest.is_zero() or all(v >= 0 for v in rest.coeffs()): return [(e, l) for e, l in zip(mons, lam) if l != 0]
    return None
