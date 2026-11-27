"""Symbolic hull vertex values of kinase sharing KS(nA, nB) (triangle hull for tier B: each 2D position at a vertex of
nB*T, T = conv{(0,0),(1,0),(0,1)}; tier A as the 1D box), deduplicated, then a size scan of the hull threshold
W_hull = max over vertex values of the largest real root, compared with max(a_P, a_K),
a_P = nB(nA + 2) - 1, a_K = nA(nB + 2) - 1.  Saves ks_vertex_values.pkl.  Usage: ks_scan.py Nmax"""
import sys, itertools, pickle, numpy as np, sympy as sp
F = pickle.load(open("ks_univ.pkl", "rb")); W = sp.Symbol("W"); nA, nB = sp.symbols("nA nB", positive=True)
def isA(s): return str(s)[0] in "apqk"
vals = {}
for m, c in F:
    e = sp.sympify(c); ss = sorted([s for s in e.free_symbols if s != W], key=str)
    As = [s for s in ss if isA(s)]; Bn = sorted({str(s).split("_")[0].rstrip("p") + "_" + str(s).split("_")[1] for s in ss if not isA(s)})
    for ca in itertools.product(*[((-1, nA - 1) if str(s)[0] == "q" else (0, nA)) for s in As]):
        for cb in itertools.product([(0, 0), (nB, 0), (0, nB)], repeat=len(Bn)):
            sub = dict(zip(As, ca))
            for nm, (u, v) in zip(Bn, cb):
                base, lab = nm.split("_"); sub[sp.Symbol(f"{base}_{lab}")] = u; sub[sp.Symbol(f"{base}p_{lab}")] = v
            v = sp.expand(e.subs(sub))
            if v != 0: vals.setdefault(v, set()).add(m)
print(f"{len(F)} formulas, {len(vals)} distinct nonzero symbolic vertex values", flush=True)
pickle.dump({str(k): sorted(v, key=str) for k, v in vals.items()}, open("ks_vertex_values.pkl", "wb"))
Nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
polys = [sp.Poly(v, W) for v in vals if v.has(W)]
cf = [[sp.lambdify((nA, nB), c) for c in p.all_coeffs()] for p in polys]
crit = {}
for a in range(1, Nmax + 1):
    for b in range(1, Nmax + 1):
        best = -1e18; arg = None
        for i, cs in enumerate(cf):
            co = [float(f(a, b)) for f in cs]
            while len(co) > 1 and co[0] == 0: co = co[1:]
            if len(co) < 2: continue
            rr = [z.real for z in np.roots(co) if abs(z.imag) < 1e-7 * max(1, abs(z))]
            if rr and max(rr) > best + 1e-9: best = max(rr); arg = i
        aP, aK = b * (a + 2) - 1, a * (b + 2) - 1
        tag = "" if abs(best - max(aP, aK)) < 1e-7 else "  <-- differs"
        crit.setdefault(str(sp.factor(polys[arg].as_expr())), []).append((a, b))
        print(f"  (nA, nB) = ({a}, {b}): W_hull = {best:.6f}; max(aP, aK) = {max(aP, aK)}{tag}", flush=True)
print("critical vertex values:")
for k, v in crit.items(): print("  ", k, "at", v[:8], "..." if len(v) > 8 else "")
