"""Phase 23: extreme rays of the open-start rows of Proposition S150 (study for three tiers; not used by a Lean proof yet).

The start rows of an open-start short path are the level-0 rows of the middle generators with two (to level 1) or three
(to level 2) columns.  At sample points (n, W) this script finds, by linear programming, the rows that are not
nonnegative combinations of the others (the extreme rays), and checks that the extreme set is the same at every sample.

    python3 converter/short/start_extremes.py [REVIEW]      (REVIEW: the frozen v2.31 review directory)

Writes converter/short/start_extremes.json.  Numerical (scipy); the Lean proof will need exact cone certificates.
"""
import json, os, sys
OUT = os.path.dirname(os.path.abspath(__file__))
R = sys.argv[1] if len(sys.argv) > 1 else os.environ.get('REVIEW', os.path.join(OUT, '..', '..', '..', 'enzyme-loading-code', 'review'))
sys.path.insert(0, os.path.join(R, 'lib'))
os.chdir(R)
import sympy as sp, numpy as np
from scipy.optimize import linprog
import core_d as K
n, W = K.n, K.W
db = K.load_db()
gc = json.load(open('certificates/generator_cones.json'))
GEN = {t: set(gc['types'][t]['generators']) for t in gc['types']}
E_ = {r['id']: K.s53(r) for t in ('first', 'mid', 'last') for r in db['types'][t]}
NC = {r['id']: K.ncols(r) for t in ('first', 'mid', 'last') for r in db['types'][t]}
IDS = {t: [r['id'] for r in db['types'][t]] for t in ('first', 'mid', 'last')}
Z0 = '000000'


def extreme(X):
    keep = []
    for i in range(len(X)):
        others = np.delete(X, i, axis=0)
        r = linprog(np.zeros(len(others)), A_eq=others.T, b_eq=X[i], bounds=[(0, None)] * len(others), method='highs')
        if r.status != 0:
            keep.append(i)
    return keep


out = {}
for name, nc, tgt in (('level1', 2, K.L1), ('level2', 3, K.L2)):
    ids = [i for i in IDS['mid'] if i in GEN['mid'] and NC[i] == nc]
    sets = []
    for nv, Wv in ((1, 1), (1, 5), (2, 3), (3, 40), (5, 9)):
        vecs, idl = [], []
        for i in ids:
            v = np.array([float(sp.sympify(E_[i].get((Z0, c), 0)).subs({n: nv, W: Wv})) for c in tgt])
            if not v.any():
                continue
            u = v / np.linalg.norm(v)          # one representative per ray (proportional rows are the same ray)
            if not any(np.allclose(u, x) for x in vecs):
                vecs.append(u); idl.append(i)
        sets.append(sorted(idl[k] for k in extreme(np.array(vecs))))
    assert all(s == sets[0] for s in sets), name
    out[name] = {'generators': len(ids), 'extreme': sets[0]}
    print(name, len(ids), 'generators,', len(sets[0]), 'extreme rows (same at 5 samples)')
json.dump(out, open(os.path.join(OUT, 'start_extremes.json'), 'w'), indent=1)
