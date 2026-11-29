"""Lemma 160(a), exact: for each closed two-variable first letter (level-2 start), the ratio Y0 fixed by Lemma 115
(perp(kU).Y0 = kp_U, perp(kP).Y0 = kp_P for the nonzero rows) lies in conv(H_0), the hull of the U ratios of all closed
single-variable first letters, for every n0 >= 1 and W >= 4 n0 + 1 (Lemma 160(c) gives W + 1 >= nX + 2 n0 >= 4 n0 + 2).
Method: an LP at a sample point fixes a support of at most three hull points; the barycentric coefficients are then
solved exactly over Q(n0, W), and each numerator and denominator has coefficients of one sign after n0 = 1 + a,
W = 4 n0 + 1 + s.  The starts for which the LP finds no point of conv(H_0) are reported (Lemma 160(a) treats them with the
two extra points).  For the letters 42, 43, 44 and 45 the common ratio is outside; Lemma 160(a) then takes one ratio per lead row
(ksp_i_split.py).
Usage: ksp_i_y0_exact.py"""
import sys, numpy as np, sympy as sp
from scipy.optimize import linprog
_A = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_l1class as A, ksp_l12class as B, ksp_tletters as TL
import pickle
sys.argv = _A
n, W = sp.symbols("n W"); a, s = sp.symbols("a s", nonnegative=True)
LET = A.LET; GF = set(pickle.load(open("ksp_tgens_first.pkl", "rb")))
H0 = []
for k, (Lt, (vb, ch)) in enumerate(LET["first"]):          # all closed single-variable first letters (nine ratios)
    if len(vb) == 1:
        r = [sp.sympify(Lt.get((TL.INIT, st), 0)) for st in A.L1]
        if r[0] != 0: H0.append((sp.cancel(r[1] / r[0]), sp.cancel(r[2] / r[0])))
STARTS = []; KID = []                                      # KID: the letter's index in the list of first letters
for k, (Lt, (vb, ch)) in enumerate(LET["first"]):
    if len(vb) == 2 and k in GF:
        STARTS.append([sp.sympify(Lt.get((TL.INIT, st), 0)) for st in B.L2]); KID.append(k)
def onesign(e):
    num, den = sp.fraction(sp.together(e.subs(n, 1 + a).subs(W, 4 * (1 + a) + 1 + s)))
    ok = True
    for p in (num, den):
        p = sp.Poly(sp.expand(p), a, s)
        c = [x for x in p.coeffs() if x != 0]
        ok &= bool(c) and (all(x > 0 for x in c) or all(x < 0 for x in c))
    return ok, (sp.sign(sp.Poly(sp.expand(num), a, s).coeffs()[0]) * sp.sign(sp.Poly(sp.expand(den), a, s).coeffs()[0]) if ok else None)
SAMPLES = [(1, 6.0), (2, 12.0), (3, 40.0), (7, 200.0)]
EXTRA = [(1 - n, n + 1), (n + 1, 1 - n)]
def check(v, HULL):
    """True if Y0 of start v is in conv(HULL) for all n0 >= 1, W >= 4 n0 + 1 (exact), None if no LP point."""
    eqs = []
    for k, kp in ((v[0:2], v[2]), (v[3:5], v[5])):
        if any(x != 0 for x in k): eqs.append(((-k[1], k[0]), kp))
    H0_ = HULL
    sup = None
    for n0, Wv in SAMPLES:
        f = lambda e: float(e.subs({n: n0, W: Wv}))
        Aeq = [[f(c[0]) * f(h[0]) + f(c[1]) * f(h[1]) for h in H0_] for c, kp in eqs] + [[1.0] * len(H0_)]
        beq = [f(kp) for c, kp in eqs] + [1.0]
        r = linprog(np.zeros(len(H0_)), A_eq=np.array(Aeq), b_eq=np.array(beq), bounds=[(0, None)] * len(H0_), method="highs-ds")
        if r.status != 0: return None
        sp_ = tuple(j for j in range(len(H0_)) if r.x[j] > 1e-12)
        if sup is None: sup = sp_
    H0 = H0_
    ok_all = False
    # try the LP support, then every support of the same size, until the exact coefficients have one sign
    import itertools
    cands = [sup] + [c for c in itertools.combinations(range(len(H0)), len(eqs) + 1) if c != sup]
    for sup in cands:
        M = sp.Matrix([[c[0] * H0[j][0] + c[1] * H0[j][1] for j in sup] for c, kp in eqs] + [[1] * len(sup)])
        rhs = sp.Matrix([kp for c, kp in eqs] + [1])
        if M.shape[0] != M.shape[1] or sp.simplify(M.det()) == 0: continue
        sol = M.LUsolve(rhs)
        res = [onesign(sp.cancel(x)) for x in sol]
        if all(ok and sg >= 0 for ok, sg in res) or all((not ok and sp.simplify(x) == 0) or (ok and sg > 0) for (ok, sg), x in zip(res, sol)):
            ok_all = True; break
    return ok_all
inside = []; outside = []; fails = []; extra_ok = []; extra_fail = []
for i, v in enumerate(STARTS):
    r = check(v, H0)
    if r is None:
        outside.append(i); r2 = check(v, H0 + EXTRA); (extra_ok if r2 else extra_fail).append(i)
    else: (inside if r else fails).append(i)
L = lambda ix: [KID[i] for i in ix]
print(f"{len(STARTS)} closed level-2 starts, {len(H0)} hull points: Y0 in conv(H_0) exactly for {len(inside)}, open {L(fails)}; "
      f"not in conv(H_0) at the sample points: letters {L(outside)}; of these, in conv(H_0 + two extra points) exactly: "
      f"letters {L(extra_ok)}, open: letters {L(extra_fail)}")
