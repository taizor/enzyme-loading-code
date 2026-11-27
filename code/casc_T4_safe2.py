"""Stage 2 for the 4-tier safe side: the 14 vertex values left by casc_T4_safe.py.
Q3 = W^2 - B3 W - C3 (formula 4141, the doubly reversed form).  Lemma: C3 > 0 for all n_i >= 1, hence R3 > B3.
For each g: g = A*Q3 + r with A >= 0 coefficientwise (W, n_i - 1) and r(F + t) >= 0 coefficientwise for some lower bound
F of W_c in {H1, H2, H4, H5, H6, B3}; or factorwise with the same sign tests."""
import pickle, sympy as sp
W, t = sp.symbols("W t"); n = sp.symbols("n0:4", positive=True); n0, n1, n2, n3 = n; m = sp.symbols("m0:4")
from casc_T4_safe import H, loc, shift, nonneg
rest = pickle.load(open("casc_T4_PPPP_rest.pkl", "rb"))
sc = pickle.load(open("casc_T4_PPPP_hullV_scan2_7.pkl", "rb"))
Q3 = [sp.sympify(g, locals=loc) for g in sc["crit"] if sp.Poly(sp.sympify(g, locals=loc), W).degree() == 2][0]   # formula 4141
P3 = sp.Poly(Q3, W); B3 = -P3.coeff_monomial(W); C3 = -P3.coeff_monomial(1)
print("C3 > 0 for all sizes (C3 has nonneg coefficients in n_i - 1, constant > 0):", nonneg(sp.expand(C3.subs(shift)), list(m)) and sp.expand(C3.subs(shift)).subs({x: 0 for x in m}) > 0)
BOUNDS = dict(H, B3=B3)
def ge0(f):
    if any(nonneg(f.subs(W, F + t).subs(shift), [t, *m]) for F in BOUNDS.values()): return True
    A, r = sp.div(sp.Poly(f, W), P3)
    if A.is_zero: return False
    return nonneg(A.as_expr().subs(shift), [W, *m]) and any(nonneg(r.as_expr().subs(W, F + t).subs(shift), [t, *m]) for F in BOUNDS.values())
ok = 0
for gs in rest:
    g = sp.sympify(gs, locals=loc)
    good = ge0(g)
    if not good:
        c0, fl = sp.factor_list(g); sg = 1 if c0 > 0 else -1; good = True
        for f, e in fl:
            if ge0(f): continue
            if ge0(-f): sg *= (-1) ** e; continue
            good = False; break
        good = good and sg > 0
    ok += good
    if not good: print("UNSETTLED:", sp.factor(g))
print(f"stage 2: {ok}/{len(rest)} settled")
