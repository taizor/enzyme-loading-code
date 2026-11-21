"""Lemma 79: cone generators of the last-tier columns into the final state, by level (level 1: three-variable letters,
level 2: two-variable letters).  Generators from LPs at sample points; every other column gets an exact nonnegative
representation (coefficients rational in (n, W), single-signed after n = 1 + a, W = 2n - 1 + s).  Usage: ksp_lastcone.py level"""
import sys, pickle, numpy as np, sympy as sp
from scipy.optimize import linprog
import ksp_tletters as TL
lev = int(sys.argv[1]); W, n = sp.symbols("W n")
LET = pickle.load(open("ksp_vletters.pkl", "rb"))
ST = [s for s in TL.STATES if s[0] + s[1] + s[2] == lev]
def single_signed(expr):
    a, s_ = sp.symbols("a s")
    nu, de = sp.fraction(sp.cancel(sp.together(expr))); sg = []
    for p in (nu, de):
        p = sp.Poly(sp.expand(p.subs(W, 2 * n - 1 + s_).subs(n, 1 + a)), a, s_)
        cs = [c for c in p.coeffs() if c != 0]
        if all(c > 0 for c in cs): sg.append(1)
        elif all(c < 0 for c in cs): sg.append(-1)
        else: return 0
    return sg[0] * sg[1]
COLS = []; seen = set(); PROV = []
for Lt, (vb, ch) in LET["last"]:
    col = {i: sp.expand(Lt[(s, TL.FINAL)]) for i, s in enumerate(ST) if (s, TL.FINAL) in Lt}
    if not col: continue
    key = tuple(sorted((k, str(v)) for k, v in col.items()))
    if key not in seen: seen.add(key); COLS.append(col); PROV.append((vb, ch))
FN = [{j: sp.lambdify((n, W), e, "math") for j, e in c.items()} for c in COLS]
def num(k, nv, Wv):
    v = np.zeros(len(ST))
    for j, f in FN[k].items(): v[j] = f(nv, Wv)
    return v
samples = [(nv, Wv) for nv in (1, 2, 3, 5, 9) for Wv in (2 * nv - 0.5, 2 * nv + 3, 6 * nv + 7, 50.0 * nv, 700.0 * nv)]
def extreme(V, tol=1e-9):
    X = V / np.abs(V).max(axis=0)[None, :].clip(1e-300); X = X / np.linalg.norm(X, axis=1)[:, None]; keep = []
    for k in range(len(X)):
        if any(np.allclose(X[j], X[k], atol=1e-12) for j in range(k)): continue
        o = [j for j in range(len(X)) if j != k and not np.allclose(X[j], X[k], atol=1e-12)]
        r = linprog(np.zeros(len(o)), A_eq=X[o].T, b_eq=X[k], bounds=(0, None), method="highs")
        if not (r.status == 0 and np.abs(X[o].T @ r.x - X[k]).max() < tol): keep.append(k)
    return set(keep)
GEN = set()
for smp in samples:
    E = extreme(np.array([num(k, *smp) for k in range(len(COLS))])); GEN |= E
GEN = sorted(GEN); print(f"level {lev}: {len(COLS)} distinct columns, {len(GEN)} generators (union over {len(samples)} samples)", flush=True)
done = 0; openl = []
for k in range(len(COLS)):
    if k in GEN: continue
    ok = False
    for smp in samples:
        A = np.array([num(g, *smp) for g in GEN]).T; b = num(k, *smp)
        res = linprog(np.random.default_rng(k).random(len(GEN)), A_eq=A, b_eq=b, bounds=(0, None), method="highs-ds")
        if res.status != 0: continue
        sup = [GEN[j] for j in np.where(res.x > 1e-10)[0]]; rows = sorted(set().union(*[COLS[g].keys() for g in sup]) | set(COLS[k].keys()))
        M = sp.Matrix([[COLS[g].get(r, 0) for g in sup] for r in rows]); rhs = sp.Matrix([COLS[k].get(r, 0) for r in rows])
        sol = sp.linsolve((M, rhs), *sp.symbols(f"c0:{len(sup)}"))
        if not sol: continue
        sol = list(sol)[0]
        if any(x.free_symbols - {n, W} for x in sol): continue
        if all(sp.simplify(x) == 0 or single_signed(x) >= 1 for x in sol): ok = True; break
    if ok: done += 1
    else: openl.append(k)
print(f"level {lev}: exact nonnegative representations {done}; open {len(openl)} {openl[:20]}")
pickle.dump({"gen": [(PROV[g], COLS[g]) for g in GEN], "open": openl}, open(f"ksp_lastcone_{lev}.pkl", "wb"))
import collections
print("generator kinds:", dict(collections.Counter(tuple(sorted(v[0] for v in PROV[g][0])) for g in GEN)))
