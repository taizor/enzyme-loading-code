"""Cone placement of the open vertex-type U parts of the S88 class: u = sum lambda_k (monomial x certified U part) + mu e_f with
lambda_k >= 0 (LP search, exact check). Then F(u) >= sum lambda_k F(u_k) + mu >= 0 by positive homogeneity and superadditivity of
F(v) = s_f - h(-s_U) (cone lemma). usage: python3 explore/v223/cone_open.py OUT.pkl"""
import sys, json, gzip, pickle, time
sys.path.insert(0, 'lib')
import sympy as sp, numpy as np
from scipy.optimize import linprog
from fractions import Fraction
cert = json.load(gzip.open('certificates/s88_cert.json.gz', 'rt'))
a, b, c = sp.symbols('a b c', positive=True); W = sp.Symbol('W')
B, C = sp.symbols('B C', nonnegative=True)
L = {'a': a, 'b': b, 'c': c, 'W': W}
def parse(k): return tuple(sp.expand(sp.sympify(x, locals=L).subs({b: 1 + B, c: 1 + C})) for x in k.split('|'))
good = [k for k, v in cert['u'].items() if v['mode'] != 'open']
openk = [k for k, v in cert['u'].items() if v['mode'] == 'open']
G = [parse(k) for k in good]
MON = [sp.Integer(1), B, C, W]
gens = [(i, m, tuple(sp.expand(m * x) for x in g)) for i, g in enumerate(G) for m in MON]
res = {}
t0 = time.time()
for k in openk:
    u = parse(k)
    def coeffs(e):
        return dict(sp.Poly(e, B, C, W).terms()) if e != 0 else {}
    # monomials of each component
    comps = []
    for j in range(3):
        mons = set(coeffs(u[j]))
        for _, _, g in gens:
            mons |= set(coeffs(g[j]))
        comps.append(sorted(mons))
    rows_eq, rhs_eq, rows_ub, rhs_ub = [], [], [], []
    gc = [[coeffs(g[j]) for j in range(3)] for _, _, g in gens]
    uc = [coeffs(u[j]) for j in range(3)]
    for j in range(3):
        for mo in comps[j]:
            row = [float(gc[i][j].get(mo, 0)) for i in range(len(gens))]
            if j == 0:      # s_f(u) - sum lambda s_f(g) = mu e_f part: coefficientwise >= 0
                rows_ub.append(row); rhs_ub.append(float(uc[0].get(mo, 0)))
            else:
                rows_eq.append(row); rhs_eq.append(float(uc[j].get(mo, 0)))
    sol = linprog(np.zeros(len(gens)), A_ub=np.array(rows_ub), b_ub=np.array(rhs_ub), A_eq=np.array(rows_eq), b_eq=np.array(rhs_eq), bounds=(0, None), method='highs')
    ok = None
    if sol.status == 0:
        nz = [(i, Fraction(x).limit_denominator(10 ** 6)) for i, x in enumerate(sol.x) if x > 1e-12]
        rem = [sp.expand(u[j] - sum(sp.Rational(q.numerator, q.denominator) * gens[i][2][j] for i, q in nz)) for j in range(3)]
        if rem[1] == 0 and rem[2] == 0 and (rem[0] == 0 or all(x >= 0 for x in sp.Poly(rem[0], B, C, W).coeffs())):
            ok = [(good[gens[i][0]], str(gens[i][1]), q.numerator, q.denominator) for i, q in nz]
    res[k] = ok
    print('ok' if ok else ('lp' if sol.status == 0 else 'infeasible'), len(ok) if ok else '', round(time.time() - t0), flush=True)
pickle.dump(res, open(sys.argv[1], 'wb'))
