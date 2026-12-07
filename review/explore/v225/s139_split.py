import sys, json, itertools
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v225')
import sympy as sp, core_d as K, lev2 as L2
from sided_all import Fs, RAYS
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
ST = L2.starts(db, gc); n = L2.n0s; W = K.W
PTS = [(0, 0), (n, -n), (-n, n), (1, 0), (0, 1), (n + 1, -n), (-n, n + 1), (1 - n, n), (n, 1 - n), (1 - n, n + 1), (n + 1, 1 - n)]
def num(e, nv, Wv):
    try:
        return float(sp.sympify(e).subs({n: nv, W: Wv}))
    except Exception:
        return -1.0
for s in ['first-017', 'first-018', 'first-021', 'first-022']:
    for r in ('KU', 'PU'):
        row = ST[s][r]; pp = L2.perp(row)
        f = lambda p: pp[0] * p[0] + pp[1] * p[1] - row[2]
        good = []
        for i, j in itertools.combinations(range(len(PTS)), 2):
            lam = sp.together(-f(PTS[j]) / (f(PTS[i]) - f(PTS[j]))) if sp.expand(f(PTS[i]) - f(PTS[j])) != 0 else None
            if lam is None: continue
            ok = all(0 <= num(lam, nv, 4 * nv + 1 + dv) <= 1 for nv in (1, 2, 3, 7) for dv in (0, 3, 50))
            if ok: good.append((i, j, sp.factor(lam)))
        print(s, r, good[:3])
