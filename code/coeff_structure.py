"""Test the structural hypothesis on EVERY coefficient polynomial c_m(W) (stable orientation):
   c_m(W) = (polynomial with nonnegative coefficients) x (at most one 'critical' factor with a positive root),
   the critical factor being W - k or W^2 - p W - q with p, q >= 0 (a det(W I + Gamma) shape)."""
import sys, sympy as sp_
from collections import Counter
from coeffpoly import coeff_polys, W
from gencert2 import terms_cached, patterns

def classify(key):
    p = sum(v * W ** j for j, v in key)
    c, facs = sp_.factor_list(p)
    crit = []; rest = sp_.Integer(c)
    for f, e in facs:
        P = sp_.Poly(f, W)
        if any(r > 0 for r in P.real_roots()): crit.append((f, e))
        else: rest *= f ** e
    restP = sp_.Poly(sp_.expand(rest), W)
    rest_ok = all(co >= 0 for co in restP.all_coeffs()) or all(co <= 0 for co in restP.all_coeffs())
    if not crit: return ("no positive root", rest_ok, None)
    if len(crit) > 1 or crit[0][1] > 1: return ("several critical factors", rest_ok, crit)
    f = sp_.Poly(crit[0][0], W); co = f.all_coeffs()
    lead = co[0]; co = [x / lead for x in co]
    shape = (f.degree() == 1 and co[1] < 0) or (f.degree() == 2 and co[1] <= 0 and co[2] < 0)
    return ("one critical factor, det shape" if shape else f"one critical factor, other shape deg {f.degree()}", rest_ok, crit)

if __name__ == "__main__":
    from gencert import MODULES
    for name in sys.argv[1:]:
        conv = MODULES[name]; terms, rank, species = terms_cached(conv, ())
        stats = Counter(); crits = Counter(); bad = []
        for sigma, rays in patterns(conv):
            poly = coeff_polys(conv, sigma, rays, terms, rank, species)
            seen = {}
            for m, d in poly.items():
                key = tuple(sorted((j, v) for j, v in d.items() if v))
                if not key or all(v >= 0 for _, v in key): stats["all coefficients >= 0"] += 1; continue
                if key not in seen: seen[key] = classify(key)
                kind, rest_ok, crit = seen[key]
                stats[(kind, rest_ok)] += 1
                if crit: crits[str(crit[0][0])] += 1
                if kind != "one critical factor, det shape" or not rest_ok: bad.append(key)
        print(f"== {name}:")
        for k, v in stats.most_common(): print(f"   {v:9d}  {k}")
        print("   critical factors:", ", ".join(f"{f} (x{n})" for f, n in crits.most_common()))
        print(f"   exceptions: {len(bad)}", (sp_.factor(sum(v * W ** j for j, v in bad[0])) if bad else ""))
