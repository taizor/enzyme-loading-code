import sys, random, numpy as np, sympy as sp_
from vertex_fast import is_vertex
from coeffpoly import coeff_polys, W
from gencert2 import terms_cached, patterns
from gencert import MODULES
name, nsample = sys.argv[1], int(sys.argv[2])
conv = MODULES[name]; terms, rank, species = terms_cached(conv, ()); rng = random.Random(1)
def maxroot(d):
    p = sp_.Poly(sum(v * W ** j for j, v in d.items() if v), W)
    rr = [float(r) for r in p.real_roots() if r > 0]
    return max(rr) if rr else 0.0
vmax = 0.0; nvmax = 0.0; nvroots = []
for sigma, rays in patterns(conv)[:int(sys.argv[3]) if len(sys.argv) > 3 else 99]:
    poly = coeff_polys(conv, sigma, rays, terms, rank, species)
    supp = [m for m, d in poly.items() if any(v for v in d.values())]
    vars_ = sorted({v for m in supp for v, _ in m}); ix = {v: i for i, v in enumerate(vars_)}
    E = np.zeros((len(supp), len(vars_)), dtype=np.int64)
    for a, m in enumerate(supp):
        for v, e in m: E[a, ix[v]] = e
    neg = [a for a, m in enumerate(supp) if any(v < 0 for v in poly[m].values())]
    # always include the monomials with the largest roots, plus a random sample
    roots = {a: maxroot(poly[supp[a]]) for a in neg}
    top = sorted(neg, key=lambda a: -roots[a])[:nsample]
    test = list(dict.fromkeys(top + rng.sample(neg, min(nsample, len(neg)))))
    for a in test:
        v = is_vertex(E, a, rng)
        if v: vmax = max(vmax, roots[a])
        elif v is False: nvmax = max(nvmax, roots[a]); nvroots.append(round(roots[a], 4))
    print(f"{name} sigma {sigma}: tested {len(test)} (incl. top-{nsample} roots); max root among vertices {vmax:.5f}, among NON-vertices {nvmax:.5f}", flush=True)
from collections import Counter
print("non-vertex roots:", Counter(nvroots).most_common(10))
