"""exploration v2.25: Proposition S140 coefficient tests (open start, three-variable first letter)"""
import sys, json
sys.path.insert(0, 'lib')
import sympy as sp, core_d as K
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
GM = set(gc['types']['mid']['generators']); n, W = K.n, K.W
n0, nL, Ms, a0, aL, mM, w = sp.symbols('n0 nL M a0 aL mM w', nonnegative=True)
SUB = {n0: 1 + a0, nL: 1 + aL, Ms: 2 + mM}
Wb = n0 * Ms * (3 * nL + 4) - 2
def poly(e): return sp.Poly(sp.expand(sp.sympify(e).subs({W: Wb + w}).subs(SUB)), a0, aL, mM, w)
def sign(e):
    if sp.expand(e) == 0: return 0
    c = poly(e).coeffs()
    return 1 if all(x >= 0 for x in c) else (-1 if all(x <= 0 for x in c) else None)
starts = set()
for r in db['types']['mid']:
    if r['id'] in GM and K.ncols(r) == 3:
        E = K.s53(r); v = [sp.expand(sp.sympify(E.get(('000000', s), 0)).subs(n, n0)) for s in K.L2]
        for i in range(3):
            if any(e != 0 for e in v[3 * i:3 * i + 3]): starts.add((i,) + tuple(v[3 * i:3 * i + 3]))
grows = set()
for _, c in K.last_cols(db, set(gc['types']['last']['generators'])):
    c = [sp.expand(sp.sympify(e).subs(n, nL)) for e in c]
    for i in range(3):
        if any(e != 0 for e in c[3 * i:3 * i + 3]): grows.add((i,) + tuple(c[3 * i:3 * i + 3]))
bad = 0; cnt = 0
for st in starts:
    i, kt, pt, kp0 = st
    if i == 2:
        ok = all(sign(kp0 - s * x) in (0, 1) for x in (kt, pt) for s in (1, -1)); bad += not ok; continue
    l, o = (kt, pt) if i == 0 else (pt, kt)
    assert sign(l) == 1 and all(sign(l - s * o) in (0, 1) for s in (1, -1)), st
    sk = sign(kp0)
    if sk is None:
        akp = sum(abs(c) * sp.Mul(*[v ** k for v, k in zip((a0, aL, mM, w), m)]) for m, c in poly(kp0).terms())
        mx = akp + poly(l).as_expr(); zb = None
    else:
        akp = sk * kp0 if sk else 0
        dm = sign(akp - l)
        mx = akp if dm in (0, 1) else (l if dm == -1 else akp + l)
    zb = (mx + l) * Ms - l
    if sk is None: print('kp0 mixed', st)
    for g in grows:
        if g[0] != i: continue
        _, Gk, Gp, Gq = g
        Gl, Go = (Gk, Gp) if i == 0 else (Gp, Gk)
        so, sq, sl = sign(Go), sign(Gq), sign(Gl)
        B = l * Gl - abs(so or 0) * (o if sign(o) in (0, 1) else -o) * so * Go * (1 if so else 0) - (sq or 0) * Gq * zb
        B = l * Gl - (sign(o) or 1) * o * (so or 0) * Go - (sq or 0) * Gq * zb
        s = sign(B); cnt += 1
        if s not in (0, 1): bad += 1; print('FAIL', st, g, s, so, sq)
print(cnt, 'U checks', bad, 'fail')
kpb = 0
for g in grows:
    if g[0] == 2:
        _, a_, b_, q = g
        e = q - (sign(a_) or 1) * a_ - (sign(b_) or 1) * b_
        kpb += sign(e) not in (0, 1)
print('KP parts fail', kpb)
