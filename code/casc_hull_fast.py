"""Fast hull analysis for larger cascades: vertex values are fingerprinted numerically (exact integers at 3 sample points of
(n_t, W)), deduplicated, and only distinct ones are expanded symbolically.  Also checks per-tier translation invariance and
affinity (on the formulas).  Output: <pkl>_hullV.pkl  {str(g): [formula ids]}.  Usage: casc_hull_fast.py formulas.pkl"""
import sys, pickle, itertools, random, sympy as sp
from casc_hull import load, tier_of, W
d, T, F, sig = load(sys.argv[1])
nsym = sp.symbols(f"n0:{T}", positive=True)
random.seed(5)
SAMPLES = [tuple(random.randint(7, 97) for _ in range(T)) + (random.randint(101, 997),) for _ in range(3)]
print(f"T = {T}, phos = {d['phos']}: {len(F)} formulas", flush=True)
cs = sp.symbols(f"c0:{T}"); inv = aff = 0
fp = {}
for i, (m, c) in enumerate(F):
    xs = sorted([x for x in c.free_symbols if x != W], key=str)
    sub = {x: x + cs[tier_of(x)[0]] for x in xs}
    inv += sp.expand(c.subs(sub, simultaneous=True) - c) == 0
    aff += (not xs) or all(dg <= 1 for mon in sp.Poly(c, *xs).monoms() for dg in mon)
    f = sp.lambdify([W] + xs, c, "math")
    kinds = [tier_of(x) for x in xs]
    for corner in itertools.product((0, 1), repeat=len(xs)):
        key = []
        for smp in SAMPLES:
            ns, Wv = smp[:T], smp[T]
            vals = [((-1, ns[t] - 1) if k == "q" else (0, ns[t]))[b] for (t, k), b in zip(kinds, corner)]
            key.append(f(Wv, *vals))
        key = tuple(key)
        if key not in fp: fp[key] = (i, corner, set())
        fp[key][2].add(i)
    if i % 500 == 0: print(i, len(fp), flush=True)
print(f"translation invariant per tier: {inv}/{len(F)}; affine: {aff}/{len(F)}; distinct vertex fingerprints: {len(fp)}", flush=True)
V = {}
for key, (i, corner, ids) in fp.items():
    m, c = F[i]; xs = sorted([x for x in c.free_symbols if x != W], key=str)
    vals = [((-1, nsym[tier_of(x)[0]] - 1) if tier_of(x)[1] == "q" else (0, nsym[tier_of(x)[0]]))[b] for x, b in zip(xs, corner)]
    g = sp.expand(c.subs(dict(zip(xs, vals))))
    V.setdefault(str(g), set()).update(ids)
print(f"distinct symbolic vertex values: {len(V)}")
pickle.dump({g: sorted(ids) for g, ids in V.items()}, open(sys.argv[1].replace(".pkl", "_hullV.pkl"), "wb"))
