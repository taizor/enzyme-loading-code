"""All certificate coefficients as exact polynomials in W (complex -> W, other factors -> 1), per flux pattern.
Prints the distinct polynomials that are negative somewhere on W > 0, with counts and largest positive root."""
import os, sys, time
os.environ.setdefault("PYTHONHASHSEED", "0")
from collections import defaultdict, Counter
import sympy as sp_
from poscheck import mono_mul
from gencert2 import terms_cached, patterns

W = sp_.Symbol("W")

def coeff_polys(conv, sigma, rays, terms, rank, species):
    enz = sorted({E for E, _, _ in conv}); cpl = {E: [s for s in species if s.startswith(E + ":")] for E in enz}
    Jalts = {c: [(((f"l{k}", 1),), int(round(abs(float(r[c]))))) for k, r in enumerate(rays) if abs(float(r[c])) > 1e-12] for c in range(len(conv))}
    sg = -1 if int(rank) % 2 else 1
    poly = defaultdict(lambda: defaultdict(int))
    for (ch, comp), coeff in terms.items():
        xalts = [((), 0)]
        for s_ in comp:
            nm = species[s_]
            alts = ([(((f"u_{nm}", 1),), 0)] + [(((cc, 1),), 1) for cc in cpl[nm]]) if nm in cpl else [(((nm, 1),), 0)]
            xalts = [(mono_mul(xm, a), j + aj) for xm, j in xalts for a, aj in alts]
        parts = [((), int(coeff))]
        for r, kind in ch:
            c = r // 2; s = sigma[c]
            if (kind == "f") == (s > 0):
                other = f"b{r}" if kind == "f" else f"f{r}"
                alts = [(((other, 1),), 1)] + Jalts[c]
            else:
                alts = [((((f"b{r}" if kind == "b" else f"f{r}"), 1),), 1)]
            parts = [(mono_mul(pm, a), pc * ac) for pm, pc in parts for a, ac in alts]
        for xm, j in xalts:
            for pm, pc in parts:
                poly[mono_mul(pm, xm)][j] += sg * pc
    return poly

def analyse(conv, label):
    terms, rank, species = terms_cached(conv, ())
    allneg = Counter(); roots = {}
    for sigma, rays in patterns(conv):
        poly = coeff_polys(conv, sigma, rays, terms, rank, species)
        for m, d in poly.items():
            key = tuple(sorted((j, v) for j, v in d.items() if v))
            if not key or all(v >= 0 for _, v in key): continue
            allneg[key] += 1
    print(f"== {label}: {len(allneg)} distinct coefficient polynomials with a negative coefficient")
    rows = []
    for key, cnt in allneg.items():
        p = sum(v * W ** j for j, v in key)
        rr = [float(r) for r in sp_.Poly(p, W).real_roots() if r > 0]
        rows.append((max(rr) if rr else 0.0, cnt, sp_.factor(p)))
    rows.sort(key=lambda t: -t[0])
    for mx, cnt, p in rows[:12]:
        print(f"   largest root {mx:8.5f}  x{cnt:6d}   {p}")
    print(f"   ... polynomials with no positive root: {sum(1 for r in rows if r[0] == 0)}")

if __name__ == "__main__":
    from gencert import MODULES
    for name in sys.argv[1:]:
        analyse(MODULES[name], name)
