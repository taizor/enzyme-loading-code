import sys, json, itertools
sys.path.insert(0, 'lib')
import sympy as sp, core_d as K
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
n, W = K.n, K.W
n1s, n0s = sp.symbols('np n0', positive=True)
GM = set(gc['types']['mid']['generators']); GF = set(gc['types']['first']['generators'])
SL = K.singles(db)
# H'_0: closed first letters (all generators with one column) ratios, n = n'
H0 = set(); D0 = set()
for r in db['types']['first']:
    if r['id'] in GF and K.ncols(r) == 1:
        E = K.s53(r); v = [sp.expand(sp.sympify(E.get(('001001', s), 0)).subs(n, n1s)) for s in K.L1]
        if v[0] != 0:
            y = (sp.simplify(v[1] / v[0]), sp.simplify(v[2] / v[0])); H0.add(y)
            if all(x == 0 for x in v[3:]): D0.add(y)
print('H0', H0, 'D0', D0)
lets = [(nm, sp.expand(g.subs(n, n0s)), sp.expand(a.subs(n, n0s)), sp.expand(b.subs(n, n0s))) for nm, (g, a, b, *_r) in SL.items()]
H1 = {(sp.expand(g * p[0] + a), sp.expand(g * p[1] + b)) for nm, g, a, b in lets for p in H0}
D1 = {(sp.expand(g * p[0] + a), sp.expand(g * p[1] + b)) for nm, g, a, b in lets if nm.startswith(('X', 'uT')) for p in H0} | \
     {(sp.expand(g * p[0] + a), sp.expand(g * p[1] + b)) for nm, g, a, b in lets if nm.startswith('C0') for p in D0}
print(len(H1), len(D1))
starts = []
for r in db['types']['mid']:
    if r['id'] in GM and K.ncols(r) == 2:
        E = K.s53(r)
        v = [sp.expand(sp.sympify(E.get(('000000', s), 0)).subs(n, n0s)) for s in K.L1]
        if any(x != 0 for x in v):
            starts.append((r['id'], K.name(r), v))
print(len(starts))
from collections import Counter
print(Counter((x[2][0] != 0, any(e != 0 for e in x[2][3:6]), any(e != 0 for e in x[2][6:9])) for x in starts))
for s in starts[:6]: print(s)

# convex-combination search
import random
samples = [(1, 1, 3), (1, 1, 2), (2, 3, 9), (5, 2, 6), (1, 7, 21), (3, 1, 2), (4, 4, 11), (1, 2, 5)]   # (n', n0, W) with W >= 3 n0 - 1 (mostly)
def num(e, s): return float(sp.sympify(e).subs({n1s: s[0], n0s: s[1], W: s[2]}))
def inside(y, P, s):
    import numpy as np
    A = np.array([[num(p[0], s) for p in P], [num(p[1], s) for p in P], [1.0] * len(P)])
    b = np.array([num(y[0], s), num(y[1], s), 1.0])
    try:
        lam = np.linalg.solve(A, b) if len(P) == 3 else None
    except Exception:
        return False
    return lam is not None and all(l > -1e-9 for l in lam)
res = {}
for sid, nm, v in starts:
    y = (sp.simplify(v[1] / v[0]), sp.simplify(v[2] / v[0]))
    dead = all(e == 0 for e in v[3:])
    P = sorted(D1 if dead else H1, key=str)
    # candidate points: on the numeric hull at sample 2
    import numpy as np
    from scipy.spatial import ConvexHull
    s0 = samples[2]
    pts = np.array([[num(p[0], s0), num(p[1], s0)] for p in P])
    hv = sorted(set(ConvexHull(pts).vertices))
    cand = [P[i] for i in hv]
    found = None
    for tri in itertools.combinations(cand, 3):
        if all(inside(y, tri, s) for s in samples):
            found = tri; break
    res[sid] = (nm, y, dead, found)
    if not found: print('NO TRIANGLE', sid, nm, y)
print(sum(1 for r in res.values() if r[3]), 'of', len(res))
import pickle; pickle.dump(res, open('/tmp/w26/s141_tri.pkl', 'wb'))
