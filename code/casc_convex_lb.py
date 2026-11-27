"""Convex-combination certificate: rho_f <= U (f(U + t) >= 0 coefficientwise) and U <= W* because a convex combination of
valid lower bounds L_i (each L_i <= W*, validated against a core) dominates U coefficientwise in m = n - 1:
sum lambda_i L_i - U >= 0 => U <= max L_i <= W*.  lambda found by LP (scipy), then rounded to rationals and verified exactly.
Usage: casc_convex_lb.py T scan.pkl open.pkl extra_lbs.txt"""
import sys, pickle, itertools, sympy as sp, numpy as np
from fractions import Fraction
from scipy.optimize import linprog
T = int(sys.argv[1]); SP, OP, EX = sys.argv[2], sys.argv[3], sys.argv[4]
N = sp.symbols(f"n0:{T}"); m = sp.symbols(f"m0:{T}"); W, t = sp.symbols("W t"); loc = {f"n{i}": N[i] for i in range(T)}; loc["W"] = W
base = {N[i]: 1 + m[i] for i in range(T)}
def nn(e): e = sp.expand(sp.sympify(e).subs(base)); return e == 0 or all(c >= 0 for c in sp.Poly(e, *m, t).coeffs())
from casc_assign_unsafe_core import cores
CORES = [sp.expand(h) for h in cores(SP, T)]
pool = [sp.expand(-sp.Poly(h, W).all_coeffs()[1]) for h in CORES] + [sp.expand(sp.sympify(l, locals=loc)) for l in open(EX).read().splitlines() if l.strip()]
pool = list(dict.fromkeys(pool))
LBS = [L for L in pool if any(nn(-h.subs(W, L)) for h in CORES)]
print(len(LBS), "valid lower bounds", flush=True)
LBm = [sp.Poly(sp.expand(L.subs(base)), *m) for L in LBS]
def convex_dominates(U):
    Um = sp.Poly(sp.expand(U.subs(base)), *m)
    monos = sorted({mo for P in LBm + [Um] for mo in P.monoms()})
    A = np.array([[-float(P.coeff_monomial(mo)) for P in LBm] for mo in monos])   # -(sum lam L) <= -U
    b = np.array([-float(Um.coeff_monomial(mo)) for mo in monos])
    res = linprog(np.zeros(len(LBS)), A_ub=A, b_ub=b, A_eq=np.ones((1, len(LBS))), b_eq=[1], bounds=[(0, 1)] * len(LBS), method="highs")
    if res.status != 0: return None
    for den in (1, 2, 3, 4, 6, 8, 12, 24, 100, 1000):
        lam = [Fraction(round(x * den), den) for x in res.x]; s = sum(lam)
        if s == 0: continue
        lam = [x / s for x in lam]
        comb = sp.expand(sum(sp.Rational(x.numerator, x.denominator) * L for x, L in zip(lam, LBS)) - U)
        if nn(comb): return [(str(x), str(L)) for x, L in zip(lam, LBS) if x != 0]
    return None
facs = {}
for kk in pickle.load(open(OP, "rb"))["rest"]:
    _, fl = sp.factor_list(sp.expand(sp.sympify(kk, locals=loc)))
    for f, e in fl:
        if not f.has(W): continue
        cs = sp.Poly(f, W).all_coeffs(); f = sp.expand(-f if cs[0].could_extract_minus_sign() else f)
        if all(nn(c) for c in sp.Poly(f, W).all_coeffs()): continue
        facs.setdefault(f, []).append(kk)
ok = set()
for f in facs:
    P = sp.Poly(f, W); a = -P.all_coeffs()[1]
    am = sp.Poly(sp.expand(a.subs(base)), *m)
    apm = sp.expand(sum(c * sp.prod([m[i]**e for i, e in enumerate(mo)]) for mo, c in am.terms() if c > 0).subs({m[i]: N[i] - 1 for i in range(T)}))
    found = None
    cands = [a, apm, apm + 1, a + 1, apm + 2] + [apm + x for x in N] + [apm + 2 * x for x in N] + [apm + N[i] * N[j] for i in range(T) for j in range(i + 1, T)] + [apm + N[i] * N[j] + N[i] for i in range(T) for j in range(T) if i != j]
    for U in cands:
        if not nn(f.subs(W, U + t)): continue
        print('   upper point ok:', U, flush=True)
        cert = convex_dominates(sp.expand(U))
        if cert: found = (str(U), cert); break
    print(P.degree(), "SETTLED" if found else "OPEN", found if found else "", flush=True)
    if found: ok.add(f)
vals = pickle.load(open(OP, "rb"))["rest"]
print(f"factors {len(ok)}/{len(facs)}; values settled {sum(all(f in ok for f, ks in facs.items() if kk in ks) for kk in vals)}/{len(vals)}")
