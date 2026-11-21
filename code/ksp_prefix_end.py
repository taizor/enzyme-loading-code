"""Lemma 72 (prefix end).  Every middle letter's column into the final state is a nonnegative combination of last letters'
columns into the final state, with coefficients rational in (n, W) and >= 0 for n >= 1, W >= 2n - 1 (exact; support from
an LP at a sample point, then sympy linsolve; sign check as in ksp_tcone_proof.py)."""
import pickle, numpy as np, sympy as sp
from scipy.optimize import linprog
import ksp_tletters as TL
W, n = sp.symbols("W n"); FIN = TL.FINAL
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
LET = pickle.load(open("ksp_vletters.pkl", "rb")); IDX = {s: i for i, s in enumerate(TL.STATES)}
def col(Lt): return {IDX[si]: sp.expand(e) for (si, so), e in Lt.items() if so == FIN}
OPEN = [c for c in (col(Lt) for Lt, _ in LET["mid"]) if c]
CLOS = [c for c in (col(Lt) for Lt, _ in LET["last"]) if c]
def num(c, nv, Wv):
    v = np.zeros(20)
    for j, e in c.items(): v[j] = float(e.subs({n: nv, W: Wv}))
    return v
samples = [(2, 7.0), (1, 3.0), (3, 40.0), (5, 9.0)]
CN = {s: np.array([num(c, *s) for c in CLOS]) for s in samples}
done = 0; openl = []
for k, o in enumerate(OPEN):
    ok = False
    for smp in samples:
        A = CN[smp].T; b = num(o, *smp)
        res = linprog(np.zeros(len(CLOS)), A_eq=A, b_eq=b, bounds=(0, None), method="highs-ds")
        if res.status != 0: continue
        sup = list(np.where(res.x > 1e-10)[0]); rows = sorted(set().union(*[CLOS[j].keys() for j in sup]) | set(o.keys()))
        M = sp.Matrix([[CLOS[j].get(r, 0) for j in sup] for r in rows]); rhs = sp.Matrix([o.get(r, 0) for r in rows])
        sol = sp.linsolve((M, rhs), *sp.symbols(f"c0:{len(sup)}"))
        if not sol: continue
        sol = list(sol)[0]
        if any(x.free_symbols - {n, W} for x in sol): continue
        if all(sp.simplify(x) == 0 or single_signed(x) >= 1 for x in sol): ok = True; break
    if ok: done += 1
    else: openl.append(k)
print(f"prefix end: {len(OPEN)} middle-letter final columns; exact nonnegative representations {done}; open {len(openl)} {openl[:20]}")
