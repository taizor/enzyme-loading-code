"""Hull analysis for a general cascade (formulas from casc_univ.py).
 - sign normalisation: stable sign <=> sigma * det > 0, sigma fixed by the all-free monomial (u's x deepest free form) -> +1
 - per-tier translation invariance (x, p, q of tier t and kappa_t shift together), affinity in every position
 - hull vertex values: tier t positions x, p, kappa_t in [0, n_t], q in [-1, n_t - 1]  (symbolic n_t)
 - for given sizes: W_hull = max over vertex values of sup{W > 0 : g(W) < 0}  (safe loading >= 1/W_hull)
Usage: python3 casc_hull.py formulas.pkl [sizes like 1,1,1 2,1,1 ...]"""
import sys, pickle, itertools, sympy as sp, numpy as np
W = sp.Symbol("W")

def load(path):
    d = pickle.load(open(path, "rb")); T = d["T"]
    F = [(m, sp.sympify(c)) for m, c in d["formulas"]]
    # sigma: coefficient of the monomial (all u's) x free X of the last tier
    sig = None
    for m, c in F:
        if sum(1 for v in m if v[0] != "u") == 1 and any(v[0] == "X" and v[1] == T - 1 for v in m) and len(set(v for v in m if v[0] == "u")) == len(m) - 1:
            sig = int(sp.sign(c)); break
    F = [(m, sp.expand(sig * c)) for m, c in F]
    return d, T, F, sig

def tier_of(sym):
    s = str(sym)
    if s[0] == "k": return int(s[1:]), "k"
    return int(s[1:].split("_")[0]), s[0]

def checks(T, F):
    inv = aff = 0; cs = sp.symbols(f"c0:{T}")
    for m, c in F:
        xs = [x for x in c.free_symbols if x != W]
        sub = {x: x + cs[tier_of(x)[0]] for x in xs}
        inv += sp.expand(c.subs(sub, simultaneous=True) - c) == 0
        aff += (not xs) or all(d <= 1 for mon in sp.Poly(c, *xs).monoms() for d in mon)
    return inv, aff

def vertex_values(T, F, nsym):
    V = {}
    for i, (m, c) in enumerate(F):
        xs = sorted([x for x in c.free_symbols if x != W], key=str)
        rngs = []
        for x in xs:
            t, k = tier_of(x); n = nsym[t]
            rngs.append((-1, n - 1) if k == "q" else (0, n))
        for vals in itertools.product(*rngs):
            V.setdefault(sp.expand(c.subs(dict(zip(xs, vals)))), set()).add(i)
    return V

def Whull(V, nsym, sizes):
    best = 0.0; arg = None
    for g, ids in V.items():
        gn = sp.Poly(g.subs(dict(zip(nsym, sizes))), W)
        co = [float(x) for x in gn.all_coeffs()]
        if gn.degree() <= 0:
            if co and co[0] < 0: return float("inf"), (g, ids)
            continue
        if co[0] < 0: return float("inf"), (g, ids)
        rts = [r.real for r in np.roots(co) if abs(r.imag) < 1e-9 and r.real > 0]
        for r in rts:
            if gn.eval(r * (1 - 1e-9)) < 0 and r > best: best = r; arg = (g, ids)
    return best, arg

if __name__ == "__main__":
    d, T, F, sig = load(sys.argv[1])
    print(f"T = {T}, phos = {d['phos']}: {len(F)} formulas; sigma = {sig}")
    inv, aff = checks(T, F); print(f"   translation invariant per tier: {inv}/{len(F)}; affine in every position: {aff}/{len(F)}")
    nsym = sp.symbols(f"n0:{T}", positive=True)
    V = vertex_values(T, F, nsym); print(f"   distinct hull vertex values: {len(V)}")
    pickle.dump({str(g): sorted(ids) for g, ids in V.items()}, open(sys.argv[1].replace(".pkl", "_hullV.pkl"), "wb"))
    for spec in sys.argv[2:]:
        sizes = [int(v) for v in spec.split(",")]
        w, (g, ids) = Whull(V, nsym, sizes)
        print(f"   sizes {sizes}: W_hull = {w:.6f}  from {sp.factor(g)}  (formulas {sorted(ids)[:4]})")
