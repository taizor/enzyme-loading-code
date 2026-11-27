"""For leftover monic quadratics g: show rho_g <= rho_h for a monic quadratic core h, via r = g - h = alpha W + beta:
alpha >= 0 and alpha^2 h(-beta/alpha) <= 0 (so -beta/alpha <= rho_h, hence g(rho_h) = r(rho_h) >= 0) and h(B_g / 2) <= 0
(so rho_h lies right of the vertex of g, hence rho_h >= rho_g); all coefficientwise in m = n - 1.
Also for alpha = 0: beta >= 0 suffices with the vertex condition.  Usage: casc_quad_vs_core.py T assignsafe2.pkl"""
import sys, pickle, sympy as sp
T = int(sys.argv[1]); R = pickle.load(open(sys.argv[2], "rb"))
N = sp.symbols(f"n0:{T}"); m = sp.symbols(f"m0:{T}"); W = sp.Symbol("W"); loc = {f"n{i}": N[i] for i in range(T)}; loc["W"] = W
sub = {N[i]: 1 + m[i] for i in range(T)}
def nn(e): e = sp.expand(e.subs(sub)); return e == 0 or all(c >= 0 for c in sp.Poly(e, *m).coeffs())
cores = [sp.expand(sp.sympify(c, locals=loc)) for c in R["cores"]]; quads = [h for h in cores if sp.Poly(h, W).degree() == 2]
ok = 0
for k in R["rest"]:
    g = sp.expand(sp.sympify(k, locals=loc)); P = sp.Poly(g, W); done = None
    if P.degree() == 2 and P.LC() == 1:
        Bg = -P.all_coeffs()[1]
        for j, h in enumerate(quads):
            r = sp.Poly(sp.expand(g - h), W); al = r.coeff_monomial(W); be = r.coeff_monomial(1)
            vert = nn(-sp.expand(4 * h.subs(W, Bg / 2)))
            if not vert: continue
            if al == 0 and nn(be): done = j; break
            if al != 0 and nn(al) and nn(-sp.expand(al**2 * h.subs(W, -be / al))): done = j; break
    print(("settled by quadratic core %d" % done) if done is not None else "OPEN", "  ", str(sp.factor(g))[:110]); ok += done is not None
print(f"{ok}/{len(R['rest'])} settled")
# --- cubic cores: h = q(W) g + r(W), r = alpha W + beta; h(rho_g) = r(rho_g) <= 0  =>  rho_h >= rho_g (h monic).
#     r(rho_g) <= 0 holds if -alpha >= 0 and alpha^2 g(-beta/alpha) <= 0 (then -beta/alpha <= rho_g), or alpha = 0, beta <= 0.
cubics = [h for h in cores if sp.Poly(h, W).degree() == 3]; ok2 = 0
for k in R["rest"]:
    g = sp.expand(sp.sympify(k, locals=loc)); done = None
    for j, h in enumerate(cubics):
        q, r = sp.div(sp.Poly(h, W), sp.Poly(g, W)); al = r.coeff_monomial(W); be = r.coeff_monomial(1)
        if al == 0 and nn(-be): done = j; break
        Bq = -sp.Poly(g, W).all_coeffs()[1]; Cq = -sp.Poly(g, W).all_coeffs()[2]
        if al != 0 and nn(-al) and nn(-sp.expand(be**2 + Bq * al * be - Cq * al**2)): done = j; break
    print(("cubic core %d dominates" % done) if done is not None else "OPEN (cubic test)", "  ", str(sp.factor(g))[:90]); ok2 += done is not None
print(f"{ok2}/{len(R['rest'])} settled by a cubic core")
