"""Phase 28: data of the cone reduction of the U parts of the class that rises at L - 2 (Proposition S91, (C1)).

    python3 -I converter/s91_u/gen_s91u.py <review dir of v2.31> <base list .txt> <out .lean>

* Base vectors: the 19 certified base U parts (S91UBaseData) and their mirrors (s1 <-> s2): 38 extreme rays of the
  cone of the non-coupled U parts.  U triangles: three base vectors whose Cramer determinant has sign-definite
  coefficients in (A, B, C, w) (as in S91KPDef).
* Pieces: the U part of a tail (r, s, e) is sum_p B_p(r) u_p(s, e) over the three level-2 parts; u_p is a Cramer
  combination of the generator parts of S91KPData, so the U part is a nonnegative combination of the pieces
  B_p(r) g.  A piece of a representative U block is given a U triangle, or marked bad (58 pieces are outside the cone).
* Part triangles (Phase 29): each part u_p(s, e) is a Cramer combination of three generator parts of S91KPData,
  chosen (exhaustive exact search in (B, C, w')) so that the vertices with a nonzero coefficient avoid, as far as
  possible, the generators whose piece is bad for some rise: only 104 of the 934 parts need a bad vertex.
* Tails: a tail whose part triangles still use a bad piece with a nonzero coefficient (1,512 tails) gets its own U
  triangle (the U part itself); the 48 coupled tails (U part outside the cone, (C1) fails) are listed.  Everything is
  checked by the kernel (S91UPieces, S91UExc*).
"""
import sys, os, re, ast, json, gzip, itertools, pickle, collections
REV, BL, OUT = sys.argv[1:4]
sys.path.insert(0, os.path.join(REV, 'lib'))
import letters as L
L.gauge = lambda s: 1
import sympy as sp, numpy as np, flint
import core_d as K
n, W = K.n, K.W
db = K.load_db(); mids, lasts = db['types']['mid'], db['types']['last']
LD = os.path.dirname(OUT)
src = open(os.path.join(LD, 'TailCov.lean')).read()
riseL = [int(x) for x in re.search(r'def riseL : List Nat := \[([^\]]*)\]', src).group(1).split(',')]
lastL = [int(x) for x in re.search(r'def lastL : List Nat := \[([^\]]*)\]', src).group(1).split(',')]
SI = [0, 1, 2, 3, 4, 5, 6] + list(range(529, 550))
a, b, c = sp.symbols('a b c')
loc = {'a': a, 'b': b, 'c': c, 'W': W}
dat = open(os.path.join(LD, 'S91KPData.lean')).read()
def lean_list(name):
    return dat.split(f'def {name} : ')[1].split(':= ', 1)[1].split('\n\n')[0].split('\n/--')[0].split('\ndef')[0]
tris27 = ast.literal_eval(lean_list('tris').replace('true', 'True').replace('false', 'False'))
memH = ast.literal_eval(lean_list('memH'))
bb, cc, WW = sp.symbols('b c W')
def lpl(P, vs):
    e = 0
    for co, ex in P:
        t = co
        for v, k in zip(vs, ex): t *= v ** k
        e += t
    return sp.expand(e)
GENS = []
for p in range(3):
    GENS.append([[lpl(P, (b, c, W)) for P in g] for g in ast.literal_eval(lean_list(f'gens{p}'))])
# ---- base vectors
d = json.load(gzip.open(os.path.join(REV, 'certificates/u_parts_cert.json.gz'), 'rt'))
keys = list(d.keys())
reps = [int(x) for x in open(BL).read().split()]
BASE = [tuple(sp.sympify(x, locals=loc) for x in keys[i].split('|')) for i in reps]
BASE += [(u[0], u[2], u[1]) for u in BASE]
openU = {tuple(sp.expand(sp.sympify(x, locals=loc)) for x in k.split('|')) for k, v in d.items() if v == 'open'}
# ---- flint (A, B, C, w), W = 2 Ka + b c + w - 1 (the S91KPDef point)
ctx = flint.fmpz_mpoly_ctx.get(('A', 'B', 'C', 'w'), 'lex')
gA, gB, gC, gw = ctx.gens(); one = ctx.from_dict({(0, 0, 0, 0): 1})
fa, fb, fc = 1 + gA, 1 + gB, 1 + gC; Ka = fb * (fc + 2) * (fa + 1); fW = 2 * Ka + fb * fc + gw - 1
fcache = {}
def tofl(e):
    e = sp.expand(e)
    if e not in fcache:
        r = 0 * one
        if e != 0:
            for mon, co in sp.Poly(e, a, b, c, W).terms():
                t = one * int(co)
                for bs, k in zip((fa, fb, fc, fW), mon):
                    if k: t = t * bs ** k
                r = r + t
        fcache[e] = r
    return fcache[e]
def sgn(p):
    if p.is_zero(): return 0
    cs = [int(x) for x in p.coeffs()]
    return 1 if min(cs) >= 0 else (-1 if max(cs) <= 0 else None)
def const(p):
    return dict(zip(p.monoms(), [int(x) for x in p.coeffs()])).get((0, 0, 0, 0), 0)
def det3(x, y, z): return x[0] * (y[1] * z[2] - y[2] * z[1]) - x[1] * (y[0] * z[2] - y[2] * z[0]) + x[2] * (y[0] * z[1] - y[1] * z[0])
Bf = [[tofl(e) for e in u] for u in BASE]
samples = [(av, bv, cv, (av + 1) * bv * (cv + 2) * Pp + bv * cv) for av in (1, 3, 7) for bv in (1, 4) for cv in (1, 5) for Pp in (2, 10)]
def num(vec):
    f = sp.lambdify((a, b, c, W), list(vec), 'numpy')
    return np.array([np.broadcast_to(np.array(f(*s), dtype=float), (3,)) for s in samples])
Bn = np.array([num(u) for u in BASE])
TT = list(itertools.combinations(range(len(BASE)), 3)); TA = np.array(TT)
Bi, Bj, Bk = Bn[TA[:, 0]], Bn[TA[:, 1]], Bn[TA[:, 2]]
C1, C2, C3 = np.cross(Bj, Bk), np.cross(Bk, Bi), np.cross(Bi, Bj)
Dn = np.einsum('tsk,tsk->ts', Bi, C1)
okD = np.array([t for t in range(len(TT)) if (Dn[t] > 0).all() or (Dn[t] < 0).all()]); sD = np.sign(Dn[okD, 0])
Dex = {}; UTRI = []; utIdx = {}
def tri_for(vec):
    vn = num(vec)[None]; vf = [tofl(e) for e in vec]
    n1 = np.einsum('tsk,tsk->ts', np.broadcast_to(vn, C1[okD].shape), C1[okD]) * sD[:, None]
    n2 = np.einsum('tsk,tsk->ts', np.broadcast_to(vn, C2[okD].shape), C2[okD]) * sD[:, None]
    n3 = np.einsum('tsk,tsk->ts', np.broadcast_to(vn, C3[okD].shape), C3[okD]) * sD[:, None]
    m = np.minimum(np.minimum(n1.min(1), n2.min(1)), n3.min(1))
    sc = 1e-9 * np.abs(Dn[okD]).max(1) * max(1.0, float(np.abs(vn).max()))
    order = np.argsort(-m / (np.abs(Dn[okD]).min(1) + 1e-300))
    for q in order:
        if m[q] < -sc[q]: break
        t = int(okD[q]); i, j, k = TT[t]
        if t not in Dex:
            D = det3(Bf[i], Bf[j], Bf[k]); ds = sgn(D); Dex[t] = ds if (ds and const(ds * D) > 0) else 0
        ds = Dex[t]
        if not ds: continue
        ns = [sgn(det3(vf, Bf[j], Bf[k])), sgn(det3(Bf[i], vf, Bf[k])), sgn(det3(Bf[i], Bf[j], vf))]
        if all(x is not None and x * ds >= 0 for x in ns):
            key = (i, j, k, ds)
            if key not in utIdx: utIdx[key] = len(UTRI); UTRI.append(key)
            return utIdx[key]
    for t in range(len(TT)):                      # exhaustive fallback (exact)
        i, j, k = TT[t]
        if t not in Dex:
            D = det3(Bf[i], Bf[j], Bf[k]); ds = sgn(D); Dex[t] = ds if (ds and const(ds * D) > 0) else 0
        ds = Dex[t]
        if not ds: continue
        ns = [sgn(det3(vf, Bf[j], Bf[k])), sgn(det3(Bf[i], vf, Bf[k])), sgn(det3(Bf[i], Bf[j], vf))]
        if all(x is not None and x * ds >= 0 for x in ns):
            key = (i, j, k, ds)
            if key not in utIdx: utIdx[key] = len(UTRI); UTRI.append(key)
            return utIdx[key]
    return None
# ---- U blocks and representatives
RM = [K.block(K.s53(mids[i]), K.L1, K.L2) for i in riseL]
ublk = {}; urep = []
for r in range(144):
    row = []
    for p in range(3):
        Bm = tuple(sp.expand(RM[r][i, 3 * p + j]) for i in range(3) for j in range(3))
        if all(e == 0 for e in Bm): row.append(None); continue
        ublk.setdefault(p, {}); dd = ublk[p]
        if Bm not in dd: dd[Bm] = r
        row.append(dd[Bm])
    urep.append(row)
print('U block reps', {p: len(v) for p, v in ublk.items()}, flush=True)
pieceH = {}
for p, dd in ublk.items():
    for Bm, r in dd.items():
        for g, gv in enumerate(GENS[p]):
            w = tuple(sp.expand(sum(Bm[3 * i + j].subs(n, a) * gv[j] for j in range(3))) for i in range(3))
            pieceH[(r, p, g)] = tri_for(w) if any(x != 0 for x in w) else 0 if False else (tri_for(w) if any(x != 0 for x in w) else -1)
nb = sum(1 for v in pieceH.values() if v is None)
print('pieces', len(pieceH), 'bad', nb, 'U triangles', len(UTRI), flush=True)
# ---- part triangles avoiding the bad generators
badr = collections.defaultdict(set)
for r in range(144):
    for p in range(3):
        rr = urep[r][p]
        if rr is None: continue
        for g in range(len(GENS[p])):
            if pieceH.get((rr, p, g)) is None: badr[(p, g)].add(r)
c3 = flint.fmpz_mpoly_ctx.get(('B', 'C', 'w'), 'lex')
hB, hC, hw = c3.gens(); one3 = c3.from_dict({(0, 0, 0): 1})
hb, hc = 1 + hB, 1 + hC; hW3 = 5 * hb * hc + 8 * hb - 1 + hw
def tofl3(e):
    e = sp.expand(e); r = 0 * one3
    if e != 0:
        for mon, co in sp.Poly(e, b, c, W).terms():
            t = one3 * int(co)
            for bs, k in zip((hb, hc, hW3), mon):
                if k: t = t * bs ** k
            r = r + t
    return r
def const3(p): return dict(zip(p.monoms(), [int(x) for x in p.coeffs()])).get((0, 0, 0), 0)
S2 = [K.block(K.s53(mids[i]), K.L2, K.L2) for i in SI]
COL = []
for i in lastL:
    E = K.s53(lasts[i]); COL.append([sp.expand(E.get((s, '111111'), 0)) for s in K.L2])
V2 = {}
for si in range(28):
    for ei in range(33):
        V2[(si, ei)] = (S2[si].subs(n, b) * sp.Matrix([x.subs(n, c) for x in COL[ei]])).applyfunc(sp.expand)
G3 = [[[tofl3(e) for e in g] for g in GENS[p]] for p in range(3)]
PTRI = []; ptIdx = {}; ptCache = {}
def ptri_for(p, u):
    if (p, u) in ptCache: return ptCache[(p, u)]
    G = G3[p]; uf = [tofl3(e) for e in u]; best = None
    for (i, j, k) in itertools.combinations(range(len(G)), 3):
        D = det3(G[i], G[j], G[k]); ds = sgn(D)
        if not ds or const3(ds * D) <= 0: continue
        Ns = [det3(uf, G[j], G[k]), det3(G[i], uf, G[k]), det3(G[i], G[j], uf)]
        ns = [sgn(x) for x in Ns]
        if not all(x is not None and x * ds >= 0 for x in ns): continue
        cost = len(set().union(*[badr[(p, g)] for g, N in zip((i, j, k), Ns) if not N.is_zero()]))
        if best is None or cost < best[0]: best = (cost, (p, i, j, k, ds), [N.is_zero() for N in Ns])
        if cost == 0: break
    key = best[1]
    if key not in ptIdx: ptIdx[key] = len(PTRI); PTRI.append(key)
    ptCache[(p, u)] = (ptIdx[key], best[2])
    return ptCache[(p, u)]
pmemH = []; zH = []
for si in range(28):
    for ei in range(33):
        row = []; zr = []
        for p in range(3):
            u = tuple(V2[(si, ei)][3 * p + j] for j in range(3))
            t, zf = ptri_for(p, u)
            row.append(t); zr += [3 * p + v for v in range(3) if zf[v]]
        pmemH.append(row); zH.append(zr)
print('part triangles', len(PTRI), flush=True)
# ---- tails
exc = collections.defaultdict(list); ncoup = 0; ndir = 0; FAIL = []
for r in range(144):
    for si in range(28):
        for ei in range(33):
            k = 33 * si + ei
            badT = False
            for p in range(3):
                rr = urep[r][p]
                if rr is None: continue
                _, i, j, kk, _ = PTRI[pmemH[k][p]]
                for v, g in enumerate((i, j, kk)):
                    if (3 * p + v) not in zH[k] and pieceH.get((rr, p, g)) is None: badT = True
            if not badT: continue
            u = tuple(sp.expand(x.subs(n, a)) for x in (RM[r][0:3, :] * V2[(si, ei)]))
            if u in openU:
                exc[r].append((k, 0)); ncoup += 1; continue
            t = tri_for(u) if any(x != 0 for x in u) else 0
            if t is None: FAIL.append((r, si, ei)); continue
            exc[r].append((k, t + 1)); ndir += 1
print('direct tails', ndir, 'coupled', ncoup, 'U triangles', len(UTRI), 'FAIL', len(FAIL), flush=True)
assert not FAIL
# ---- Lean
def lpoly(e):
    e = sp.expand(e)
    if e == 0: return '[]'
    out = []
    for mon, co in sp.Poly(e, a, b, c, W).terms():
        ex = list(mon)
        while ex and ex[-1] == 0: ex.pop()
        out.append(f"({int(co)}, [{', '.join(map(str, ex))}])")
    return '[' + ', '.join(out) + ']'
O = ['/-', '  Phase 28-29: data of the cone reduction of the U parts of the class that rises at L - 2 (generated by',
     '  converter/s91_u/gen_s91u.py; untrusted hints, checked in S91UPieces.lean and S91UExc*.lean).', '-/',
     'import EnzymeLoadingLean.PolyCert', '', 'namespace EL.S91UData', 'open EL', '', 'set_option maxRecDepth 20000', '']
O.append('/-- base vectors (polynomials in a, b, c, W): the 21 certified base parts, then their mirrors -/')
for i, u in enumerate(BASE): O.append(f'def bv{i} : List Poly := [' + ', '.join(lpoly(e) for e in u) + ']')
O.append('def baseV : List (List Poly) := [' + ', '.join(f'bv{i}' for i in range(len(BASE))) + ']\n')
O.append('/-- U triangles (i, j, k, orientation) of base vectors -/')
O.append('def utris : List (Nat × Nat × Nat × Bool) := [' + ', '.join(f"({i}, {j}, {k}, {'true' if ds > 0 else 'false'})" for i, j, k, ds in UTRI) + ']\n')
O.append('/-- U blocks: rise r ↦ part ↦ representative rise (none: zero block) -/')
O.append('def urepH : List (List (Option Nat)) := [' + ', '.join('[' + ', '.join('none' if x is None else f'some {x}' for x in row) + ']' for row in urep) + ']\n')
ng = [len(GENS[p]) for p in range(3)]
for p in range(3):
    rows = []
    for r in range(144):
        if not any((r, p, g) in pieceH for g in range(ng[p])): rows.append('[]'); continue
        rows.append('[' + ', '.join(str((pieceH[(r, p, g)] + 1) if pieceH.get((r, p, g)) is not None else 0) for g in range(ng[p])) + ']')
    O.append(f'def ptab{p} : List (List Nat) := [' + ', '.join(rows) + ']')
O.append('/-- pieces table: part ↦ representative rise ↦ generator ↦ U triangle + 1 (0: bad piece) -/')
O.append('def ptab : List (List (List Nat)) := [ptab0, ptab1, ptab2]\n')
O.append('/-- part triangles of the U route (part, i, j, k, orientation) of generator parts of S91KPData -/')
O.append('def ptris : List (Nat × Nat × Nat × Nat × Bool) := [' + ', '.join(f"({p}, {i}, {j}, {k}, {'true' if ds > 0 else 'false'})" for p, i, j, k, ds in PTRI) + ']\n')
O.append('/-- part triangle of (s, e, p): 33 s + e ↦ part ↦ index in ptris -/')
O.append('def pmemH : List (List Nat) := [' + ', '.join('[' + ', '.join(map(str, rw)) + ']' for rw in pmemH) + ']\n')
O.append('/-- zero Cramer numerators of the part triangles: 33 s + e ↦ codes 3 p + v -/')
O.append('def zH : List (List Nat) := [' + ', '.join('[' + ', '.join(map(str, rw)) + ']' for rw in zH) + ']\n')
O.append('/-- exceptional tails per rise: (33 s + e, 0 = coupled | t + 1 = U triangle t of the U part) -/')
for r in range(144):
    O.append(f'def exc{r} : List (Nat × Nat) := [' + ', '.join(f'({k}, {h})' for k, h in exc[r]) + ']')
O.append('def excH : List (List (Nat × Nat)) := [' + ', '.join(f'exc{r}' for r in range(144)) + ']\n')
O.append('end EL.S91UData\n')
open(OUT, 'w').write('\n'.join(O))
print('written', OUT)
