"""Open values of casc_assign_safe.py: division by the quadratic candidates.  g = A(W) Q_j(W) + r(W) (r linear in W);
if A and r have nonnegative coefficients at W = B_j + t (B_j <= R_j since C_j >= 0), then g >= 0 for W >= R_j.
Also tries g against L + t where L = K_i + B_j - ... no; reports the numerical largest root vs W* on a grid for what is left.
Usage: casc_assign_rest.py T formulas.pkl hullV.pkl"""
import sys, pickle, itertools, numpy as np, sympy as sp
T = int(sys.argv[1]); VP = sys.argv[3]; R = pickle.load(open(VP.replace("_hullV.pkl", "_assignsafe.pkl"), "rb"))
N = sp.symbols(f"n0:{T}"); m = sp.symbols(f"m0:{T}"); W, t = sp.symbols("W t"); loc = {f"n{i}": N[i] for i in range(T)}; loc["W"] = W
sub = {N[i]: 1 + m[i] for i in range(T)}
LIN = [sp.sympify(s, locals=loc) for s in R["LIN"]]; QUAD = [tuple(sp.sympify(x, locals=loc) for x in q) for q in R["QUAD"]]
def _nnC(C):
    e = sp.expand(C.subs({N[i]: 1 + m[i] for i in range(T)})); return e == 0 or all(c >= 0 for c in sp.Poly(e, *m).coeffs())
QUAD_ALL = QUAD; QUAD = [q for q in QUAD if _nnC(q[1])]   # B <= R only when C >= 0
def nn(e): e = sp.expand(e.subs(sub)); return e == 0 or all(c >= 0 for c in sp.Poly(e, *m, t).coeffs())
open_ = []
for k in R["rest"]:
    g = sp.expand(sp.sympify(k, locals=loc)); done = False
    for B, C in QUAD:
        Q = W**2 - B * W - C; A, r = sp.div(sp.Poly(g, W), sp.Poly(Q, W))
        if nn(A.as_expr().subs(W, B + t)) and nn(r.as_expr().subs(W, B + t)): done = True; break
    if not done:
        # factor and try each factor
        c, fl = sp.factor_list(g); ok = True
        for f, e in fl:
            if not f.has(W): continue
            fo = False
            for s in (1, -1):
                ff = s * f
                if any(nn(ff.subs(W, K + t)) for K in LIN + [b for b, c_ in QUAD]): fo = True; break
                for B, C in QUAD:
                    A, r = sp.div(sp.Poly(ff, W), sp.Poly(W**2 - B * W - C, W))
                    if nn(A.as_expr().subs(W, B + t)) and nn(r.as_expr().subs(W, B + t)): fo = True; break
                if fo: break
            ok = ok and fo
        done = ok
    if not done: open_.append(g)
print(f"{len(R['rest'])} open values; settled by division by a quadratic: {len(R['rest']) - len(open_)}; still open {len(open_)}")
grid = list(itertools.product(range(1, 9), repeat=T))
for g in open_:
    worst = -1e9; at = None; f = sp.lambdify(list(N), sp.Poly(g, W).all_coeffs())
    for s in grid:
        cs = np.array(f(*s), float); r = np.roots(cs); r = r[np.abs(r.imag) < 1e-9].real
        Ws = max([float(K.subs(dict(zip(N, s)))) for K in LIN] + [max(np.roots([1, -float(B.subs(dict(zip(N, s)))), -float(C.subs(dict(zip(N, s))))]).real) for B, C in QUAD_ALL])
        if len(r) and r.max() - Ws > worst: worst = r.max() - Ws; at = s
    print(f"   max(root - W*) on n <= 8: {worst:.4g} at {at};  {str(sp.factor(g))[:150]}")
pickle.dump(open_, open(VP.replace("_hullV.pkl", "_assignopen.pkl"), "wb"))
