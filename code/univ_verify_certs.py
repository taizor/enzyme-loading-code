"""Independent exact re-verification of the stage-2 certificates (univ_lp2_*.pkl) with sympy rationals.
For every certificate: mu, sigma_k have nonnegative coefficients, mu has a POSITIVE constant term (so mu > 0 on the whole
nonnegative region, no limiting argument needed), and  mu*g - sum sigma_k h_k - sum tau_k e_k  expands to a polynomial
with nonnegative coefficients.  Also checks that every stage-1 failure has a certified polynomial in both regions."""
import sys, glob, pickle, sympy as sp
from univ_lp2 import regions
def poly_of(entries, gens):
    return sp.Add(*[c * sp.Mul(*[v ** e for v, e in zip(gens, mon)]) for mon, c in entries]) if entries else sp.Integer(0)
polys = pickle.load(open("univ_fail_polys.pkl", "rb"))
done = {}; bad = []
for f in sorted(glob.glob("univ_lp2_*_*.pkl")):
    d, b = pickle.load(open(f, "rb")); done.update(d); bad += b
ok = 0; nomu0 = []; fail = []
for key in polys:
    if key not in done: fail.append((key, "missing")); continue
    cert = done[key]
    for name, R in zip(("R_a", "R_rr"), regions(key)):
        lev, items = cert[name]; gens = R["gens"]
        mu = poly_of([(k[1], sp.Rational(v.numerator, v.denominator)) for k, v in items if k[0] == "mu"], gens)
        expr = sp.expand(mu * R["g"])
        for k, v in items:
            c = sp.Rational(v.numerator, v.denominator)
            if k[0] == "s": expr -= sp.expand(c * sp.Mul(*[x ** e for x, e in zip(gens, k[2])]) * R["ineqs"][k[1]])
            elif k[0] in ("t+", "t-"):
                sgn = 1 if k[0] == "t+" else -1
                expr -= sp.expand(sgn * c * sp.Mul(*[x ** e for x, e in zip(gens, k[2])]) * R["eqs"][k[1]])
            if c < 0 and k[0] in ("mu", "s"): fail.append((key, name, "negative multiplier"))
        P = sp.Poly(sp.expand(expr), *gens)
        if any(c < 0 for c in P.coeffs()): fail.append((key, name, "negative coefficient"))
        mu0 = sp.Poly(mu, *gens).coeff_monomial(tuple([0] * len(gens))) if mu != 0 else 0
        if mu0 <= 0: nomu0.append((key, name))
        ok += 1
print(f"verified {ok} region certificates for {len(polys)} polynomials; failures: {len(fail)}; without positive mu constant: {len(nomu0)}")
pickle.dump((fail, nomu0), open("univ_verify.pkl", "wb"))
