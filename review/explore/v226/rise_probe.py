import sys, json
sys.path.insert(0, 'lib')
import sympy as sp, core_d as K
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
n, W = K.n, K.W
GM = set(gc['types']['mid']['generators'])
v = sp.symbols('f y1 y2 c D1 D2 p Q1 Q2')
rises = []
for r in db['types']['mid']:
    if r['id'] in GM and K.ncols(r) == 2:
        E = K.s53(r)
        if any((a, b) in E for a in K.L1 for b in K.L2):
            M = sp.Matrix(9, 9, lambda i, j: sp.sympify(E.get((K.L1[i], K.L2[j]), 0)))
            l = (sp.Matrix([list(v)]) * M).applyfunc(sp.expand)
            rises.append((r['id'], K.name(r), l))
print(len(rises), 'rise generators')
KU = set(); KP = set(); dead = set()
for rid, nm, l in rises:
    for i, lab in ((0, 'KU'), (1, 'PU'), (2, 'KP')):
        row = tuple(l[3 * i:3 * i + 3])
        if any(x != 0 for x in row):
            (KP if lab == 'KP' else KU).add((lab, row))
            if lab != 'KP':
                dead.add((lab, tuple(sp.expand(x.subs({v[3]: 0, v[4]: 0, v[5]: 0, v[6]: 0, v[7]: 0, v[8]: 0})) for x in row)))
print('distinct KU/PU forms', len(KU), 'KP forms', len(KP), 'dead forms', len({d for d in dead if any(x != 0 for x in d[1])}))
for x in list(KU)[:4]: print(x)
for x in list(KP)[:3]: print(x)
