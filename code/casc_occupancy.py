"""Tightness of hull vertex values by tier occupancy (number of non-enzyme species per tier, with multiplicity).
For each value g: at sample sizes, ratio = (largest real root of g in W where g changes sign) / W*(n), W* = max over words
(and R_T for even T).  Reports, per occupancy vector, the max ratio and how often it reaches 1 (critical).
Usage: casc_occupancy.py T formulas.pkl hullV.pkl"""
import sys, pickle, random, itertools, numpy as np, flint, sympy as sp
from collections import defaultdict
from casc_grammar2 import words, ev
T = int(sys.argv[1]); d = pickle.load(open(sys.argv[2], "rb")); V = pickle.load(open(sys.argv[3], "rb"))
F = d["formulas"]
def occ(m): return tuple(sum(1 for v in m if v[0] != "u" and v[1] == t) for t in range(T))
random.seed(5)
SZ = sorted({tuple(random.randint(1, 8) for _ in range(T)) for _ in range(40)} | {(1,) * T, (2,) * T, (3,) * T})
n = sp.symbols(f"n0:{T}"); Wsym = sp.Symbol("W")
Ks = [sp.lambdify(n, ev(w, list(n))) for w in words(T)]
Wstar = []
for s in SZ:
    k = max(f(*s) for f in Ks)
    if T % 2 == 0:
        Kr = ev(("d", "m") + ("g", "m") * ((T - 2) // 2), list(s)); C = s[0] ** 2 * np.prod([x + 1 for x in s[1:]])
        k = max(k, max(np.roots([1, -(Kr + s[0] - 1), Kr * (s[0] - 1) - C]).real))
    Wstar.append(float(k))
x = flint.fmpz_poly([0, 1])
def ratio(k):
    code = compile(k, "<v>", "eval"); best = 0.0
    for s, ws in zip(SZ, Wstar):
        env = {f"n{i}": s[i] for i in range(T)}; env["W"] = x
        p = eval(code, {}, env)
        if not isinstance(p, flint.fmpz_poly): continue
        c = [int(v) for v in p.coeffs()][::-1]
        while c and c[0] == 0: c.pop(0)
        if len(c) < 2: continue
        r = np.roots(np.array(c, float)); r = r[np.abs(r.imag) < 1e-7 * (1 + np.abs(r))].real
        r = r[r > 0]
        if len(r): best = max(best, r.max() / ws)
    return best
if __name__ == "__main__":
    cls = defaultdict(lambda: [0, 0.0, 0, None])   # count, max ratio, # values with ratio > 1 - 1e-9, example
    for k, ids in V.items():
        rr = ratio(k)
        for o in {occ(F[i][0]) for i in ids}:
            c = cls[o]; c[0] += 1
            if rr > c[1]: c[1] = rr; c[3] = k[:80]
            if rr > 1 - 1e-9: c[2] += 1
    chain = lambda o: all(o[t] == 1 for t in range(1, T - 1))
    print(f"T = {T}: {len(V)} values, {len(cls)} occupancy vectors; sizes {len(SZ)}")
    for o, (c, mr, cr, ex) in sorted(cls.items(), key=lambda kv: -kv[1][1]):
        print(f"{str(o):22s} {'chain' if chain(o) else '     '} values {c:6d}  max root/W* {mr:.4f}  critical {cr}")
    pickle.dump(dict(cls), open(f"casc_T{T}_occupancy.pkl", "wb"))
