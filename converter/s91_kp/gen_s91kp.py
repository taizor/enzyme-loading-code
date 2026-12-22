"""Phase 27: data of the cone reduction of the K and P rows of the class that rises at L - 2 (Proposition S91).

    python3 -I converter/s91_kp/gen_s91kp.py <review dir of v2.31> <out .lean>

The level-2 vector v2(s, e) = S(b) col_e(c) of a single-variable letter s and a last generator e splits into three parts
(states 10-12, 13-15, 16-18).  For each part, every v2 part is a nonnegative combination of 14, 14 and 12 generator
parts (themselves v2 parts): a triangle (i, j, k) of generators whose Cramer determinants have sign-definite coefficients
in (B, C, w') with b = 1 + B, c = 1 + C, W = 5 b c + 8 b - 1 + w'.  The K row (states 4, 5, 6) and the mirrored P row
(states 7, 9, 8) of a tail (r, s, e) are sums over the parts of (block part of r) x (v2 part).  The search (extreme rays
at sample points, the triangles, the block representatives) is untrusted: Lean checks every triangle, every membership
and every generator test.
"""
import sys, os, json, itertools, re
REV = sys.argv[1]; OUT = sys.argv[2]
sys.path.insert(0, os.path.join(REV, 'lib'))
import letters as L
L.gauge = lambda s: 1                      # the Lean database is stored without the gauge of Theorem S53
import sympy as sp, numpy as np, flint
from scipy.spatial import ConvexHull
import core_d as K
n, W = K.n, K.W
db = K.load_db()
mids, lasts = db['types']['mid'], db['types']['last']
src = open(os.path.join(os.path.dirname(OUT), 'TailCov.lean')).read()
riseL = [int(x) for x in re.search(r'def riseL : List Nat := \[([^\]]*)\]', src).group(1).split(',')]
lastL = [int(x) for x in re.search(r'def lastL : List Nat := \[([^\]]*)\]', src).group(1).split(',')]
SI = [0, 1, 2, 3, 4, 5, 6] + list(range(529, 550))
assert len(riseL) == 144 and len(lastL) == 33 and all(K.ncols(mids[i]) == 1 for i in SI)
b, c, a = sp.symbols('b c a')
S2 = [K.block(K.s53(mids[i]), K.L2, K.L2) for i in SI]
COL = []
for i in lastL:
    E = K.s53(lasts[i]); COL.append([sp.expand(E.get((s, '111111'), 0)) for s in K.L2])
parts = [dict(), dict(), dict()]
uOf = {}
for si, M2 in enumerate(S2):
    for ei, cv in enumerate(COL):
        v = (M2.subs(n, b) * sp.Matrix([e.subs(n, c) for e in cv])).applyfunc(sp.expand)
        for p in range(3):
            u = tuple(v[3 * p:3 * p + 3])
            uOf[(si, ei, p)] = u
            if any(x != 0 for x in u):
                parts[p].setdefault(u, len(parts[p]))
print('parts', [len(x) for x in parts], flush=True)
# ---- flint, 3 variables (B, C, w') for the search
ctx = flint.fmpz_mpoly_ctx.get(('B', 'C', 'w'), 'lex')
fB, fC, fw = ctx.gens(); one = ctx.from_dict({(0, 0, 0): 1})
fb, fc = 1 + fB, 1 + fC; fW = 5 * fb * fc + 8 * fb - 1 + fw
def tofl(e):
    P = sp.Poly(sp.expand(e), b, c, W); r = 0 * one
    for mon, co in P.terms():
        t = one * int(co)
        for base, k in zip((fb, fc, fW), mon):
            if k: t = t * base ** k
        r = r + t
    return r
def sgn(p):
    if p.is_zero(): return 0
    cs = [int(x) for x in p.coeffs()]
    return 1 if min(cs) >= 0 else (-1 if max(cs) <= 0 else None)
def det3(x, y, z):
    return x[0] * (y[1] * z[2] - y[2] * z[1]) - x[1] * (y[0] * z[2] - y[2] * z[0]) + x[2] * (y[0] * z[1] - y[1] * z[0])
def const(p):
    return int(p.coefficient(0)) if False else int(dict(zip(p.monoms(), [int(x) for x in p.coeffs()])).get((0, 0, 0), 0))
samples = [(bv, cv, 5 * bv * cv + 8 * bv - 1 + wv) for bv in (1, 2, 4, 9) for cv in (1, 2, 5, 11) for wv in (0, 10, 1000, 10 ** 6)]
GENS, TRI = [], []
TRIS = []            # (p, i, j, k, orient) with i, j, k generator indices
triIdx = {}
for p in range(3):
    U = sorted(parts[p], key=lambda u: parts[p][u]); FU = [[tofl(e) for e in u] for u in U]
    f = sp.lambdify((b, c, W), [list(u) for u in U], 'numpy'); ext = set()
    for s in samples:
        A = np.array(f(*s), dtype=float); nrm = A / np.linalg.norm(A, axis=1, keepdims=True)
        m = nrm.mean(0); m /= np.linalg.norm(m); d = nrm @ m; assert d.min() > 1e-12
        e1 = np.cross(m, [1, 0, 0]); e1 /= np.linalg.norm(e1); e2 = np.cross(m, e1)
        Q = np.stack([(nrm / d[:, None]) @ e1, (nrm / d[:, None]) @ e2], 1); ext.update(ConvexHull(Q).vertices.tolist())
    G = sorted(ext)
    def tri_of(ui, Gs):
        for (i, j, k) in itertools.combinations(Gs, 3):
            D = det3(FU[i], FU[j], FU[k]); ds = sgn(D)
            if not ds or const(ds * D) <= 0: continue
            ns = [sgn(det3(FU[ui], FU[j], FU[k])), sgn(det3(FU[i], FU[ui], FU[k])), sgn(det3(FU[i], FU[j], FU[ui]))]
            if all(x is not None and x * ds >= 0 for x in ns): return (i, j, k, ds)
        return None
    fails = [ui for ui in range(len(U)) if tri_of(ui, G) is None]
    while fails:                                   # greedy extra generators
        best = max((v for v in range(len(U)) if v not in G),
                   key=lambda v: sum(1 for ui in fails if tri_of(ui, G + [v]) is not None))
        G = sorted(G + [best]); fails = [ui for ui in fails if tri_of(ui, G) is None]
    gpos = {gi: t for t, gi in enumerate(G)}
    GENS.append([U[gi] for gi in G])
    tmap = {}
    for ui in range(len(U)):
        i, j, k, ds = tri_of(ui, G)
        key = (p, gpos[i], gpos[j], gpos[k], ds)
        if key not in triIdx: triIdx[key] = len(TRIS); TRIS.append(key)
        tmap[ui] = triIdx[key]
    TRI.append(tmap)
    print('part', p, 'generators', len(G), 'triangles', len([t for t in TRIS if t[0] == p]), flush=True)
# ---- membership hints per (s, e, p)
def anytri(p):
    return next(t for t, key in enumerate(TRIS) if key[0] == p)
memH = []
for si in range(28):
    for ei in range(33):
        row = []
        for p in range(3):
            u = uOf[(si, ei, p)]
            row.append(TRI[p][parts[p][u]] if any(x != 0 for x in u) else anytri(p))
        memH.append(row)
# ---- block parts and representatives
ROWS = {0: (4, 5, 6), 1: (7, 9, 8)}
RM = [K.block(K.s53(mids[i]), K.L1, K.L2) for i in riseL]
reps = {}; repH = []
for r in range(144):
    hr = []
    for side in (0, 1):
        for p in range(3):
            Bm = tuple(sp.expand(RM[r][x - 1, 3 * p + j]) for x in ROWS[side] for j in range(3))
            if all(e == 0 for e in Bm): hr.append(None); continue
            reps.setdefault((side, p), {}); d = reps[(side, p)]
            if Bm not in d: d[Bm] = r
            hr.append(d[Bm])
    repH.append(hr)
print('reps', {k: len(v) for k, v in reps.items()}, flush=True)
# ---- check the generator tests in (A, B, C, w) (the Lean test)
c4 = flint.fmpz_mpoly_ctx.get(('A', 'B', 'C', 'w'), 'lex')
gA, gB, gC, gw = c4.gens(); o4 = c4.from_dict({(0, 0, 0, 0): 1})
ga, gb, gc_ = 1 + gA, 1 + gB, 1 + gC; Ka = gb * (gc_ + 2) * (ga + 1); gz = 2 * Ka + gb * gc_ + gw; gW = gz - 1
zp = gz - gb * gc_; Dz = Ka * gz - 2 * zp; Qp = 2 * zp - Ka
def to4(e):
    P = sp.Poly(sp.expand(e), a, b, c, W); r = 0 * o4
    for mon, co in P.terms():
        t = o4 * int(co)
        for base, k in zip((ga, gb, gc_, gW), mon):
            if k: t = t * base ** k
        r = r + t
    return r
def nn4(p): return p.is_zero() or min(int(x) for x in p.coeffs()) >= 0
ntest = 0
for (side, p), d in reps.items():
    for Bm, r in d.items():
        B4 = [to4(e.subs(n, a)) for e in Bm]
        for g in GENS[p]:
            g4 = [to4(e) for e in g]
            row = [sum((B4[3 * i + j] * g4[j] for j in range(3)), 0 * o4) for i in range(3)]
            for s1 in (1, -1):
                for s2 in (1, -1):
                    assert nn4(row[1] * Dz - s1 * row[0] * Ka - s2 * row[2] * Qp), ('test', side, p, r)
                    ntest += 1
print('generator tests', ntest, flush=True)
# ---- Lean output
def lpoly(e, vs):
    if e == 0: return '[]'
    P = sp.Poly(sp.expand(e), *vs)
    return '[' + ', '.join(f"({int(co)}, [{', '.join(map(str, mon))}])" for mon, co in P.terms()) + ']'
out = ['/-', '  Phase 27: data of the cone reduction of the K and P rows of the class that rises at L - 2 (generated by',
       '  converter/s91_kp/gen_s91kp.py; untrusted hints, every item is checked in EnzymeLoadingLean/S91KPCheck*.lean).', '-/',
       'import EnzymeLoadingLean.PolyCert', '', 'namespace EL.S91Data', 'open EL', '']
for p in range(3):
    out.append(f'/-- generator parts of part {p} (polynomials in b, c, W = variables 0, 1, 2) -/')
    out.append(f'def gens{p} : List (List Poly) := [' + ',\n  '.join('[' + ', '.join(lpoly(e, (b, c, W)) for e in g) + ']' for g in GENS[p]) + ']')
out.append('def gens : List (List (List Poly)) := [gens0, gens1, gens2]\n')
out.append('/-- triangles (part, i, j, k, orientation) -/')
out.append('def tris : List (Nat × Nat × Nat × Nat × Bool) := [' + ', '.join(f"({p}, {i}, {j}, {k}, {'true' if ds > 0 else 'false'})" for p, i, j, k, ds in TRIS) + ']\n')
out.append('/-- membership hints: (s, e) ↦ triangle of each part -/')
out.append('def memH : List (List Nat) := [' + ', '.join('[' + ', '.join(map(str, rw)) + ']' for rw in memH) + ']\n')
out.append('/-- block representatives: rise r ↦ (side, part) ↦ representative rise (or none for a zero block part) -/')
out.append('def repH : List (List (Option Nat)) := [' + ', '.join('[' + ', '.join('none' if x is None else f'some {x}' for x in hr) + ']' for hr in repH) + ']\n')
out.append('/-- the representative rises of each (side, part) -/')
out.append('def reps : List (List Nat) := [' + ', '.join('[' + ', '.join(map(str, sorted(reps.get((sd, p), {}).values()))) + ']' for sd in (0, 1) for p in range(3)) + ']\n')
out.append('end EL.S91Data\n')
open(OUT, 'w').write('\n'.join(out))
print('written', OUT)
