"""exploration v2.25: the 23 two-variable first generators (level-2 starts): rows, ratio lines kappa_perp.Y = kp."""
import sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', '..', 'lib'))
import sympy as sp
import core_d as K
n, W = K.n, K.W
db = K.load_db(); gc = json.load(open(os.path.join(os.path.dirname(__file__), '..', '..', 'certificates', 'generator_cones.json')))
FG = set(gc['types']['first']['generators'])
y1, y2 = sp.symbols('y1 y2')
for r in db['types']['first']:
    if r['id'] in FG and K.ncols(r) == 2:
        E = K.s53(r); v = [sp.expand(E.get(('001001', s), 0)) for s in K.L2]
        rows = {nm: v[3 * i:3 * i + 3] for i, nm in enumerate(('KU', 'PU', 'KP'))}
        eqs = [sp.expand(-x[1] * y1 + x[0] * y2 - x[2]) for nm, x in rows.items() if nm != 'KP' and any(e != 0 for e in x)]
        sol = sp.solve(eqs, [y1, y2], dict=True) if eqs else None
        print(r['id'], {k: x for k, x in rows.items() if any(e != 0 for e in x)}, 'Y0:', [{k: sp.factor(v_) for k, v_ in s.items()} for s in sol] if sol else sol)
