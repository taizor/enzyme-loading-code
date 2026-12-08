import sys, json
sys.path.insert(0, 'lib')
import sympy as sp, core_d as K
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
n, W = K.n, K.W
GM = set(gc['types']['mid']['generators'])
BL = ['100100', '100010', '010100', '010010']      # block at level 1: Kk, Kp, Pk, Pp
LD = ['101101', '101011', '011101', '011011']      # leads at level 2
rises = []
for r in db['types']['mid']:
    if r['id'] in GM and K.ncols(r) == 2:
        E = K.s53(r)
        if any((x, y) in E for x in K.L1 for y in K.L2):
            rises.append((r['id'], E))
bad = 0; svals = set()
for rid, E in rises:
    Mb = sp.Matrix(4, 4, lambda i, j: sp.expand(sp.sympify(E.get((BL[i], LD[j]), 0))))
    s = Mb[0, 0]
    if not (Mb - s * sp.eye(4)).is_zero_matrix: bad += 1
    svals.add(s)
print('S95a bad', bad, 'svals', svals)
# S96: leads of v R
v = sp.symbols('f y1 y2 c D1 D2 pp Q1 Q2')
forms = set()
for rid, E in rises:
    M_ = sp.Matrix(9, 9, lambda i, j: sp.sympify(E.get((K.L1[i], K.L2[j]), 0)))
    l = (sp.Matrix([list(v)]) * M_).applyfunc(sp.expand)
    forms.add((l[0], l[1], l[3], l[4]))   # KU kt, KU pt, PU kt, PU pt
print(len(forms), 'lead tuples')
for fm in list(forms)[:3]: print(fm)
# structure of the K part
okK = 0
for kt, pt, pkt, ppt in forms:
    Kkt = sum(kt.coeff(x) * x for x in v[3:6]); Kpt = sum(pt.coeff(x) * x for x in v[3:6])
    Pkt = sum(kt.coeff(x) * x for x in v[6:9]); Ppt = sum(pt.coeff(x) * x for x in v[6:9])
    a1, a2 = sp.expand(kt.coeff(v[4])), sp.expand(pt.coeff(v[5]))
    ok = kt.coeff(v[5]) == 0 and pt.coeff(v[4]) == 0 and sp.expand(a1 - a2) == 0 and Pkt == 0 and Ppt == 0
    okK += ok
    if not ok: print('Kstruct', kt, pt)
print('K structure ok', okK)
