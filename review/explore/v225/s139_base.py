import sys, json
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v225')
import sympy as sp, core_d as K, lev2 as L2
from sided_all import Fs, RAYS
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
ST = L2.starts(db, gc); n0 = L2.n0s; W = K.W
y1, y2 = sp.symbols('y1 y2')
a0, v = sp.symbols('a0 v', nonnegative=True)
sub = {n0: 1 + a0, W: 4 * (1 + a0) + 1 + v}
for s in ['first-017', 'first-018', 'first-021', 'first-022', 'first-027', 'first-028']:
    st = ST[s]
    eqs = [sp.expand(L2.perp(st[r])[0] * y1 + L2.perp(st[r])[1] * y2 - st[r][2]) for r in ('KU', 'PU')]
    Y = sp.solve(eqs, [y1, y2])
    res = []
    for r in RAYS:
        e = sp.together((Fs(False, n0 + 1, n0, r) - r[0] * Y[y1] - r[1] * Y[y2]).subs(sub))
        nu, de = sp.fraction(e)
        okn = all(c >= 0 for c in sp.Poly(sp.expand(nu), a0, v).coeffs()); okd = all(c >= 0 for c in sp.Poly(sp.expand(de), a0, v).coeffs())
        okn2 = all(c <= 0 for c in sp.Poly(sp.expand(nu), a0, v).coeffs()); okd2 = all(c <= 0 for c in sp.Poly(sp.expand(de), a0, v).coeffs())
        res.append('ok' if (okn and okd) or (okn2 and okd2) else ('?', [round(float(e.subs({a0: k, v: 0})), 3) for k in (0, 1, 4)]))
    print(s, res)
