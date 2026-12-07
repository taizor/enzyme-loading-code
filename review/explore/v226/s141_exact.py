import sys, pickle
sys.path.insert(0, 'lib')
import sympy as sp, core_d as K
W = K.W
n1s, n0s = sp.symbols('np n0', positive=True)
ap, a0, v = sp.symbols('ap a0 v', nonnegative=True)
res = pickle.load(open('/tmp/w26/s141_tri.pkl', 'rb'))
def sgn_ok(e, sub):
    nu, de = sp.fraction(sp.together(sp.sympify(e).subs(sub)))
    nu, de = sp.expand(nu), sp.expand(de)
    if nu == 0: return True
    pn = sp.Poly(nu, ap, a0, v).coeffs(); pd = sp.Poly(de, ap, a0, v).coeffs()
    return (all(c >= 0 for c in pn) and all(c >= 0 for c in pd)) or (all(c <= 0 for c in pn) and all(c <= 0 for c in pd))
bad = 0
for Wb, tag in ((2 * n0s - 1, '2n0-1'), (3 * n0s - 1, '3n0-1'), (n0s * (3 * n1s + 4) - 1, 'beta')):
    sub = {n1s: 1 + ap, n0s: 1 + a0, W: Wb.subs({n1s: 1 + ap, n0s: 1 + a0}) + v}
    ok = 0
    for sid, (nm, y, dead, tri) in sorted(res.items()):
        l = sp.symbols('l0:3')
        sol = sp.solve([sum(l[i] * tri[i][0] for i in range(3)) - y[0], sum(l[i] * tri[i][1] for i in range(3)) - y[1], sum(l) - 1], l, dict=True)[0]
        good = all(sgn_ok(sol[li], sub) for li in l)
        ok += good
        if not good and tag == 'beta': print('FAIL', sid, nm, tri, [sp.factor(sol[li]) for li in l])
    print(tag, ok, 'of', len(res))
