"""Exact cone membership: every letter of a tier type is a nonnegative combination of the generators, with coefficients
rational functions of (n, W) that are nonnegative for all n >= 1, W > n - 1 (checked as: after n = 1 + a, W = a + s,
numerator and denominator have coefficients of one sign).  Usage: ks_cone_proof.py last|mid"""
import sys, pickle, itertools, sympy as sp, numpy as np
from scipy.optimize import linprog
typ = sys.argv[1]; n, W, a, s = sp.symbols("n W a s")
d = pickle.load(open("ks_letters.pkl", "rb"))
if typ == "last": LET = sorted(d["last"], key=str); GEN = pickle.load(open("ks_last_gens.pkl", "rb"))
else:
    LET = sorted(d["mid"], key=str)
    GEN = [(1, n, 0, 0), (W - n + 1, -n * (W + 1), 0, 0), (1, 1 - n, 1, W - n + 1), (1, n + 1, 1, W + n + 1),
           (W - n + 1, -(n - 1) * (W + 1), W - n + 1, (W + 1) * (W - n + 1)), (W + 1, W * n + W + 1, W + 1, (W + 1) ** 2)]
def onesign_pos(e):
    e = sp.factor(sp.together(e))
    num, den = sp.fraction(e)
    def sg(p):
        p = sp.expand(p.subs({n: 1 + a, W: a + s}))
        if p == 0: return 0
        cs = sp.Poly(p, a, s).coeffs()
        if all(c >= 0 for c in cs): return 1
        if all(c <= 0 for c in cs): return -1
        return None
    x, y = sg(num), sg(den)
    if x is None or y is None: return False
    return x * y >= 0
Gm = sp.Matrix([list(g) for g in GEN]).T     # 4 x k
bad = 0
for l in LET:
    b = sp.Matrix(list(l)); found = False
    if all(x == 0 for x in l): continue
    for size in range(1, 5):
        for S in itertools.combinations(range(len(GEN)), size):
            A = Gm[:, list(S)]
            try:
                sol = A.gauss_jordan_solve(b)
            except ValueError:
                continue
            x, params = sol
            if params.shape[0] > 0: continue
            if all(onesign_pos(xi) for xi in x):
                found = True; break
        if found: break
    if not found: bad += 1; print("NO exact representation:", [sp.factor(v) for v in l])
print(typ, len(LET), "letters;", bad, "without an exact nonnegative representation")
