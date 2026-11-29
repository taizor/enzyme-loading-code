"""Exact cone representations: every vertex letter of a tier type is a nonnegative combination of the generators of
ksp_tgens.py, with coefficients rational in (n, W) that are >= 0 on n >= 1, W >= 2n - 1 (checked: numerator and
denominator have single-signed coefficients after n = 1 + a, W = 2n - 1 + s).  Support from the LP at a sample point,
coefficients solved exactly.  A numerator and a denominator with single-signed coefficients, not all zero, have no
zero on the open orthant a, s > 0, so there the coefficient is a well-defined nonnegative number; where a denominator
also has a zero constant term it vanishes at the corner a = s = 0, and the inequalities derived from the representation
(polynomials in n and W) extend to the boundary by continuity.  The number of such coefficients is printed.
Usage: ksp_tcone_proof.py typ"""
import sys, pickle, numpy as np, sympy as sp
from scipy.optimize import linprog
from sympy.polys.matrices import DomainMatrix
import ksp_tletters as TL
typ = sys.argv[1]
LET = pickle.load(open("ksp_vletters.pkl", "rb"))[typ]; GEN = pickle.load(open(f"ksp_tgens_{typ}.pkl", "rb"))
IDX = {s: i for i, s in enumerate(TL.STATES)}
W, n, a, s = sp.symbols("W n a s")
ENT = [{IDX[si] * 20 + IDX[so]: sp.expand(e) for (si, so), e in Lt.items()} for Lt, _ in LET]
def num(k, nv, Wv):
    v = np.zeros(400)
    for j, e in ENT[k].items(): v[j] = float(e.subs({n: nv, W: Wv}))
    return v
def single_signed(expr):
    """sign (+1/-1) if the rational function has single-signed numerator and denominator after the substitution, else 0"""
    nu, de = sp.fraction(sp.cancel(sp.together(expr)))
    sg = []
    for p in (nu, de):
        p = sp.Poly(sp.expand(p.subs(W, 2 * n - 1 + s).subs(n, 1 + a)), a, s)
        cs = [c for c in p.coeffs() if c != 0]
        if not cs: return 0
        if all(c > 0 for c in cs): sg.append(1)
        elif all(c < 0 for c in cs): sg.append(-1)
        else: return 0
    if sp.Poly(sp.expand(de.subs(W, 2 * n - 1 + s).subs(n, 1 + a)), a, s).eval({a: 0, s: 0}) == 0:
        CORNER.append(expr)
    return sg[0] * sg[1]
CORNER = []
samples = [(2, 7.0), (1, 3.0), (3, 40.0), (5, 9.0)]
GN = {nv_W: np.array([num(g, *nv_W) for g in GEN]) for nv_W in samples}
proved = 0; failed = []
for k in range(len(LET)):
    if k in GEN: continue
    ok = False
    for smp in samples:
        A = GN[smp].T; b = num(k, *smp)
        res = linprog(np.zeros(len(GEN)), A_eq=A, b_eq=b, bounds=(0, None), method="highs-ds")
        if res.status != 0: continue
        sup = [GEN[j] for j in np.where(res.x > 1e-10)[0]]
        cols = sorted(set().union(*[ENT[g].keys() for g in sup]) | set(ENT[k].keys()))
        M = sp.Matrix([[ENT[g].get(c, 0) for g in sup] for c in cols]); rhs = sp.Matrix([ENT[k].get(c, 0) for c in cols])
        try:
            sol = sp.linsolve((M, rhs), *sp.symbols(f"c0:{len(sup)}"))
        except Exception:
            continue
        if not sol: continue
        sol = list(sol)[0]
        if any(x.free_symbols - {n, W} for x in sol): continue
        if all(single_signed(x) >= 1 or sp.simplify(x) == 0 for x in sol):
            ok = True; break
    if ok: proved += 1
    else: failed.append(k)
    if (proved + len(failed)) % 25 == 0: print(f"  {proved + len(failed)} done, {len(failed)} open", flush=True)
print(f"{typ}: coefficients whose denominator vanishes at the corner n = 1, W = 1 (boundary by continuity): {len(CORNER)}")
print(f"{typ}: {len(GEN)} generators; {proved} other letters with exact nonnegative representations; open {len(failed)}: {failed[:40]}")
pickle.dump(failed, open(f"ksp_tcone_open_{typ}.pkl", "wb"))
