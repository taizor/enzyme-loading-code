"""For each core in a Newton log: is the logged size one where the core is the UNIQUE maximum among the placement's cores?
Usage: casc_newton_tie.py scan.pkl newton.log [T]"""
import sys, re, pickle, sympy as sp
import casc_decoupled_newton_lib as L
T = int(sys.argv[3]) if len(sys.argv) > 3 else 4
n = sp.symbols(f"n0:{T}"); W = sp.Symbol("W"); loc = {f"n{i}": n[i] for i in range(T)}; loc["W"] = W
crit = pickle.load(open(sys.argv[1], "rb"))["crit"]; groups = {}
for k, pts in crit.items(): groups.setdefault(L.core_of(sp.sympify(k, locals=loc), n, W), []).extend(pts)
def root(cg, ns):
    p = sp.Poly(cg.subs(dict(zip(n, ns))), W); return max(float(sp.re(r)) for r in p.nroots() if abs(sp.im(r)) < 1e-12)
full = {str(sp.factor(cg))[:90]: cg for cg in groups}
pat = re.compile(r"core (.*) at \(([\d, ]+)\), W\* = ")
for line in open(sys.argv[2]):
    mm = pat.match(line.strip())
    if not mm: continue
    cg = full[mm.group(1)]; ns = tuple(int(x) for x in mm.group(2).split(","))
    r = root(cg, ns); others = [(root(c2, ns), c2) for c2 in groups if c2 != cg]
    ties = [c2 for r2, c2 in others if abs(r2 - r) < 1e-9]; above = [c2 for r2, c2 in others if r2 > r + 1e-9]
    # smallest size where this core is the unique maximum, among its critical points
    uniq = None
    for s in sorted(set(groups[cg]), key=lambda s: (sum(s), s)):
        rr = root(cg, s)
        if all(root(c2, s) < rr - 1e-9 for c2 in groups if c2 != cg): uniq = s; break
    print(f"{mm.group(1)[:70]:70s} at {ns}: {'UNIQUE' if not ties and not above else f'ties {len(ties)}, above {len(above)}'}; first unique-max critical size {uniq}")
