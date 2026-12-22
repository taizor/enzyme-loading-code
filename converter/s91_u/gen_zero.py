"""Phase 28: the zero Cramer numerators of the part triangles of S91KPData (exact), appended to S91UData.lean.

    python3 -I converter/s91_u/gen_zero.py <review dir> EnzymeLoadingLean/S91UData.lean
"""
import sys, os, ast
REV, OUT = sys.argv[1:3]
sys.path.insert(0, os.path.join(REV, 'lib'))
import letters as L
L.gauge = lambda s: 1
import sympy as sp, flint, re
import core_d as K
n, W = K.n, K.W
db = K.load_db(); mids, lasts = db['types']['mid'], db['types']['last']
LD = os.path.dirname(OUT)
src = open(os.path.join(LD, 'TailCov.lean')).read()
lastL = [int(x) for x in re.search(r'def lastL : List Nat := \[([^\]]*)\]', src).group(1).split(',')]
SI = [0, 1, 2, 3, 4, 5, 6] + list(range(529, 550))
dat = open(os.path.join(LD, 'S91KPData.lean')).read()
def lean_list(name):
    return dat.split(f'def {name} : ')[1].split(':= ', 1)[1].split('\n\n')[0].split('\n/--')[0].split('\ndef')[0]
tris27 = ast.literal_eval(lean_list('tris').replace('true', 'True').replace('false', 'False'))
memH = ast.literal_eval(lean_list('memH'))
b, c = sp.symbols('b c')
c3 = flint.fmpz_mpoly_ctx.get(('b', 'c', 'W'), 'lex')
def to3(e):
    e = sp.expand(e); r = c3.from_dict({(0, 0, 0): 0})
    if e != 0:
        for mon, co in sp.Poly(e, b, c, W).terms(): r = r + c3.from_dict({tuple(mon): int(co)})
    return r
def lp3(P):
    r = c3.from_dict({(0, 0, 0): 0})
    for co, ex in P:
        ex = list(ex) + [0] * (3 - len(ex)); r = r + c3.from_dict({tuple(ex): co})
    return r
G3 = [[[lp3(P) for P in g] for g in ast.literal_eval(lean_list(f'gens{p}'))] for p in range(3)]
def det3(x, y, z): return x[0] * (y[1] * z[2] - y[2] * z[1]) - x[1] * (y[0] * z[2] - y[2] * z[0]) + x[2] * (y[0] * z[1] - y[1] * z[0])
S2 = [K.block(K.s53(mids[i]), K.L2, K.L2) for i in SI]
rows = []
for s in range(28):
    for e in range(33):
        E = K.s53(lasts[lastL[e]]); col = sp.Matrix([sp.expand(E.get((x, '111111'), 0)).subs(n, c) for x in K.L2])
        v2 = (S2[s].subs(n, b) * col).applyfunc(sp.expand)
        codes = []
        for p in range(3):
            u = [to3(v2[3 * p + j]) for j in range(3)]
            _, i, j, k, _ = tris27[memH[33 * s + e][p]]
            gi, gj, gk = G3[p][i], G3[p][j], G3[p][k]
            for v, N in enumerate((det3(u, gj, gk), det3(gi, u, gk), det3(gi, gj, u))):
                if N.is_zero(): codes.append(3 * p + v)
        rows.append(codes)
txt = open(OUT).read()
add = '/-- zero Cramer numerators: 33 s + e ↦ codes 3 p + v (part p, vertex position v) -/\n'
add += 'def zH : List (List Nat) := [' + ', '.join('[' + ', '.join(map(str, r)) + ']' for r in rows) + ']\n'
txt = txt.replace('end EL.S91UData', add + '\nend EL.S91UData')
open(OUT, 'w').write(txt)
print('zero numerators', sum(len(r) for r in rows))
