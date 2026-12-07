import sys, json
sys.path.insert(0, 'lib')
import sympy as sp, core_d as K
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
GM = set(gc['types']['mid']['generators']); n, W = K.n, K.W
rows = set(); ids = []
for r in db['types']['mid']:
    if r['id'] in GM and K.ncols(r) == 3:
        E = K.s53(r); v = [sp.expand(E.get(('000000', s), 0)) for s in K.L2]
        if any(e != 0 for e in v):
            ids.append(r['id'])
            for i in range(3):
                if any(e != 0 for e in v[3 * i:3 * i + 3]): rows.add((('KU', 'PU', 'KP')[i],) + tuple(v[3 * i:3 * i + 3]))
print(len(ids), 'starts', len(rows), 'distinct rows')
for r in sorted(rows, key=str)[:12]: print(r)
cols = {tuple(v) for _, v in K.last_cols(db, set(gc['types']['last']['generators']))}
grows = {(i,) + c[3 * i:3 * i + 3] for c in cols for i in range(3) if any(e != 0 for e in c[3 * i:3 * i + 3])}
print(len(cols), 'last cols', len(grows), 'distinct generator rows')
