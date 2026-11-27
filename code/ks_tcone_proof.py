"""Exact cone membership for the 6x6 vertex letters (every-tier sharing): each letter = sum_g lambda_g * generator with
lambda_g rational functions of (n, W), nonnegative on n >= 1, W >= 2n - 1 (numerator and denominator single-signed after
n = 1 + a, W = 2a + 1 + s).  Supports from LP at several sample points.  Usage: ks_tcone_proof.py typ [part k/K]"""
import sys, pickle, itertools, numpy as np, sympy as sp
from scipy.optimize import linprog
from ks_tletters import STATES, W, n
a, s = sp.symbols("a s")
typ = sys.argv[1]; part = sys.argv[2] if len(sys.argv) > 2 else "0/1"; k_, K_ = map(int, part.split("/"))
IDX = {st: i for i, st in enumerate(STATES)}
LET = pickle.load(open("ks_tletters_vert.pkl", "rb"))[typ]; GEN = pickle.load(open(f"ks_tgens_{typ}.pkl", "rb"))
def vec(Ld):
    v = [sp.Integer(0)] * 36
    for (x, y), e in Ld.items(): v[IDX[x] * 6 + IDX[y]] = e
    return v
GV = [vec(g) for g in GEN]; GF = [sp.lambdify((n, W), g) for g in GV]
def onesign(e):
    num, den = sp.fraction(sp.factor(sp.together(e)))
    def sg(p):
        p = sp.expand(p.subs({n: 1 + a, W: 2 * a + 1 + s}))
        if p == 0: return 0
        cs = sp.Poly(p, a, s).coeffs()
        return 1 if all(c >= 0 for c in cs) else (-1 if all(c <= 0 for c in cs) else None)
    x, y = sg(num), sg(den)
    return x is not None and y is not None and x * y >= 0
PTS = [(3, 9.3), (1, 2.7), (5, 41.0), (2, 1000.0), (8, 17.5)]
gen_keys = {str(g) for g in GV}
bad = []; done = 0
for li, Ld in enumerate(LET):
    if li % K_ != k_: continue
    b = vec(Ld)
    if str(b) in gen_keys: done += 1; continue
    bf = sp.lambdify((n, W), b); ok = False
    for nv, Wv in PTS:
        A = np.array([g(nv, Wv) for g in GF], float).T; bb = np.array(bf(nv, Wv), float)
        r = linprog(np.ones(len(GV)), A_eq=A, b_eq=bb, bounds=[(0, None)] * len(GV), method="highs")
        if r.status != 0: continue
        S = [i for i, x in enumerate(r.x) if x > 1e-9]
        M = sp.Matrix([[GV[g][j] for g in S] for j in range(36)]); bvec = sp.Matrix(b)
        # independent rows
        Mn = np.array([[float(GF[g](nv, Wv)[j]) for g in S] for j in range(36)])
        rows = []
        for j in range(36):
            if np.linalg.matrix_rank(Mn[rows + [j]]) > len(rows): rows.append(j)
            if len(rows) == len(S): break
        if len(rows) < len(S): continue
        try: x = M.extract(rows, list(range(len(S)))).LUsolve(bvec.extract(rows, [0]))
        except Exception: continue
        x = [sp.cancel(sp.together(xi)) for xi in x]
        if any(sp.cancel(sp.together(r_)) != 0 for r_ in (M * sp.Matrix(x) - bvec)): continue
        if all(onesign(xi) for xi in x): ok = True; break
    done += 1
    if not ok: bad.append(li)
    if done % 20 == 0: print(f"   {done} letters, {len(bad)} without proof", flush=True)
print(f"{typ} part {part}: {done} letters, without exact representation: {len(bad)} {bad[:20]}")
pickle.dump(bad, open(f"ks_tcone_bad_{typ}_{k_}of{K_}.pkl", "wb"))
