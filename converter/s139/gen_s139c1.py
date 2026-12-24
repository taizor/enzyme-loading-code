"""Phase 34: data of Step 1 of Proposition S139 (closed words that rise at tier 0), generated from the frozen v2.31
review directory.  Nothing here is trusted: every entry is checked by the kernel (S139Step1Check).

    python3 -I converter/s139/gen_s139c1.py <review dir of v2.31> <EnzymeLoadingLean dir>

* the 23 two-variable first generators (starts) and the 33 last generators with a level-2 column (state numbering of
  converter/tierdb_to_lean.py: KU = 10, 11, 12; PU = 13, 14, 15; KP = 16, 17, 18; kp = pt Y1 - kt Y2);
* start ratios Y0 = (P1, P2) / D (one for both rows, or one per row for the split starts 017, 018, 021, 022):
  D kp = pt P1 - kt P2 for the rows and D F0(u) - u.P >= 0 on the 8 rays (F0 = sided bound of tier 0);
* Step 1 vectors (t_f, t_U) of the pairs (a split start contributes its KU part and its PU part separately); all lie in
  the cone of 12 vectors (6 and their mirrors), with a triangle per vector (Kronecker checks on Dom(n0, 1, c, W));
* the 16 certificates of each of the 6 cone vectors at the cut L - 1 (pieces without U-DIAG): the Step 1 certificate of
  certificates/s139_cert.json.gz when the vector is a Step 1 vector of v2.31, else an LP search with the v2.31 tools
  (explore/v225/s139_cert.py, step1).
The last generators 175, 181, 247, 255 (the special pairs of v2.31, Step 2) are not part of this data.
"""
import sys, os, json, gzip, math, itertools
REV, LD = sys.argv[1:3]
import sympy as sp, flint
n0, c, W, b_ = sp.symbols('n0 c W b')
n = sp.Symbol('n')
db = json.load(open(os.path.join(REV, 'research', 'TIER_LETTER_DATABASE.json')))
gc = json.load(open(os.path.join(REV, 'certificates', 'generator_cones.json')))
L1 = ['001001', '001100', '001010', '100001', '100100', '100010', '010001', '010100', '010010']
RP = ['101', '011', '110']
L2 = [lp + r for lp in RP for r in RP]
def poly(terms, var):
    return sp.expand(sum(co * var ** dn * W ** dW for dW, dn, co in terms))
fpos = {r['id']: i for i, r in enumerate(db['types']['first'])}
lpos = {r['id']: i for i, r in enumerate(db['types']['last'])}
FG = sorted(fpos[g] for g in gc['types']['first']['generators'])
LG = sorted(lpos[g] for g in gc['types']['last']['generators'])
row = {}
for i in FG:
    r = db['types']['first'][i]; v = [0] * 9
    for x, y, t in r['entries']:
        if x == '001001' and y in L2: v[L2.index(y)] = poly(t, n0)
    if any(e != 0 for e in v): row[i] = v
col = {}
for k in LG:
    r = db['types']['last'][k]; v = [0] * 9
    for x, y, t in r['entries']:
        if x in L2 and y == '111111': v[L2.index(x)] = poly(t, c)
    if any(e != 0 for e in v): col[k] = v
STARTS = sorted(row); LASTS = sorted(col)
assert len(STARTS) == 23 and len(LASTS) == 33, (len(STARTS), len(LASTS))
SPECIAL = [175, 181, 247, 255]; SPLIT = [17, 18, 21, 22]
# ---- Dom(n0, 1, c, W): n0 = 1 + A, c = 1 + C, W = 2 (c + 2)(n0 + 1) + c - 1 + w
ctx = flint.fmpz_mpoly_ctx.get(('A', 'C', 'w'), 'lex')
A_, C_, w_ = ctx.gens()
def conv(e):
    e = sp.expand(e)
    if e == 0: return ctx.from_dict({})
    P = sp.Poly(e, n0, c, W); r = ctx.from_dict({})
    for (a, cc, d), co in P.terms():
        r += int(co) * (1 + A_) ** a * (1 + C_) ** cc * (2 * (3 + C_) * (2 + A_) + C_ + w_) ** d
    return r
def nonneg(p): return all(int(x) >= 0 for x in p.coeffs())
def pos(p): return (not p.is_zero()) and nonneg(p) and int(p.to_dict().get((0, 0, 0), 0)) > 0
def det3(x, y, z): return x[0] * (y[1] * z[2] - y[2] * z[1]) - x[1] * (y[0] * z[2] - y[2] * z[0]) + x[2] * (y[0] * z[1] - y[1] * z[0])
# ---- the cone: 6 vectors and their mirrors
REP = [(W**2 - W*c - W*n0 + 2*W - c - n0 + 1, W - n0 + 1, -n0),
       (W**2 - W*c - W*n0 + 2*W + c*n0 - c - n0 + 1, -W*c + c*n0 - c, c*n0),
       (W**2 - W*n0 + 2*W - c*n0 - n0 + 1, W*c - c*n0 + c, -c*n0),
       (W**2 + W*n0 + 2*W + c*n0 + c, c*n0 + c, W*c + c*n0 + c),
       (W**2 - W*c + W*n0 + 2*W - c*n0 - c, -W*c - c*n0 - c, -c*n0 - c),
       (W**2 - W*c + W*n0 + 2*W + n0 + 1, W + n0 + 1, n0 + 1)]
REP = [tuple(sp.expand(x) for x in v) for v in REP]
CONE = REP + [(v[0], v[2], v[1]) for v in REP]
CF = [tuple(conv(e) for e in v) for v in CONE]
TRI = []; triIdx = {}; ORI = {}
def tri_for(v):
    fv = tuple(conv(e) for e in v)
    for t in itertools.combinations(range(len(CONE)), 3):
        if t not in ORI:
            d = det3(*[CF[i] for i in t]); ORI[t] = 1 if pos(d) else (-1 if pos(-d) else 0)
        o = ORI[t]
        if not o: continue
        i, j, k = t
        if nonneg(o * det3(fv, CF[j], CF[k])) and nonneg(o * det3(CF[i], fv, CF[k])) and nonneg(o * det3(CF[i], CF[j], fv)):
            key = (i, j, k, o > 0)
            if key not in triIdx: triIdx[key] = len(TRI); TRI.append(key)
            return triIdx[key]
    return None
# ---- pairs
uH = []; zH = []; sH = []
for i in STARTS:
    s = row[i]
    for k in LASTS:
        if k in SPECIAL: continue
        G = col[k]
        aK = sp.expand(s[0] * G[0] + s[1] * G[1]); aP = sp.expand(s[3] * G[3] + s[4] * G[4])
        tK = (sp.expand(G[2] * s[1]), sp.expand(-G[2] * s[0])); tP = (sp.expand(G[5] * s[4]), sp.expand(-G[5] * s[3]))
        if i in SPLIT:
            hs = []
            for al, t in ((aK, tK), (aP, tP)):
                if t == (0, 0):
                    assert nonneg(conv(al)), (i, k); hs.append(1000)
                else:
                    q = tri_for((al,) + t); assert q is not None, (i, k); hs.append(q)
            sH.append((i, k, hs[0], hs[1]))
        else:
            tf = sp.expand(aK + aP); t = (sp.expand(tK[0] + tP[0]), sp.expand(tK[1] + tP[1]))
            if t == (0, 0):
                assert nonneg(conv(tf)), (i, k); zH.append((i, k))
            else:
                q = tri_for((tf,) + t); assert q is not None, (i, k); uH.append((i, k, q))
print('triangles', len(TRI), 'U pairs', len(uH), 'zero pairs', len(zH), 'split pairs', len(sH), flush=True)
# ---- start ratios
Y1, Y2 = sp.symbols('Y1 Y2')
RAYS = [((1, 0), n0 + 1), ((1, 1), n0 + 1), ((0, 1), n0 + 1), ((-1, 1), 2 * n0 + 1), ((-1, 0), n0), ((-1, -1), n0),
        ((0, -1), n0), ((1, -1), 2 * n0 + 1)]
def ratio_ok(D, P1, P2):
    return pos(conv(D)) and all(nonneg(conv(D * F - u[0] * P1 - u[1] * P2)) for u, F in RAYS)
def frac(y):
    y = [sp.together(e) for e in y]; ds = [sp.fraction(e)[1] for e in y]
    D = sp.expand(sp.lcm(ds[0], ds[1])); return D, sp.expand(sp.cancel(y[0] * D)), sp.expand(sp.cancel(y[1] * D))
def find_ratio(eqs, cands):
    if len(eqs) == 2:
        sol = sp.solve(eqs, [Y1, Y2], dict=True)
        if sol and Y1 in sol[0] and Y2 in sol[0]:
            D, P1, P2 = frac([sol[0][Y1], sol[0][Y2]])
            if ratio_ok(D, P1, P2): return D, P1, P2
        return None
    e = eqs[0]
    for val in cands:
        for z, o in ((Y2, Y1), (Y1, Y2)):
            s_ = sp.solve(e.subs(o, val), z)
            if s_:
                y = [val, s_[0]] if z == Y2 else [s_[0], val]
                D, P1, P2 = frac(y)
                if ratio_ok(D, P1, P2): return D, P1, P2
    return None
CANDS = [0, n0, -n0, 1, -1, n0 + 1, -(n0 + 1), W, -W]
RH = []
for i in STARTS:
    s = row[i]; KU, PU = s[0:3], s[3:6]
    eqK = KU[1] * Y1 - KU[0] * Y2 - KU[2]; eqP = PU[1] * Y1 - PU[0] * Y2 - PU[2]
    hasK = any(e != 0 for e in KU); hasP = any(e != 0 for e in PU)
    if i in SPLIT:
        rK = find_ratio([eqK], CANDS); rP = find_ratio([eqP], CANDS); assert rK and rP, i
        RH.append((i, rK, rP))
    else:
        eqs = ([eqK] if hasK else []) + ([eqP] if hasP else [])
        r = find_ratio(eqs, CANDS) if eqs else (sp.Integer(1), sp.Integer(0), sp.Integer(0))
        assert r is not None, i
        RH.append((i, r, r))
print('starts', len(RH), flush=True)
# ---- certificates of the 6 cone vectors
cert = json.load(gzip.open(os.path.join(REV, 'certificates', 's139_cert.json.gz'), 'rt'))
keys = {}
for kk, rec in cert['s1'].items():
    tf, tu = kk.split('|'); tu = eval(tu, {}, {'n0': n0, 'c': c, 'W': W})
    if len(tu) == 1:
        keys[(sp.expand(sp.sympify(tf, locals={'n0': n0, 'c': c, 'W': W})), sp.expand(tu[0][0]), sp.expand(tu[0][1]))] = rec
cwd = os.getcwd(); os.chdir(REV); sys.path.insert(0, os.path.join(REV, 'lib')); sys.path.insert(0, os.path.join(REV, 'explore', 'v221'))
_argv = sys.argv; sys.argv = ['x', '/dev/null']
exec(open(os.path.join(REV, 'explore', 'v225', 's139_cert.py')).read().split('def special')[0])
sys.argv = _argv; os.chdir(cwd)
import lev2 as L2m, uparts as Um, core_d as Km
CERTS = []
for v in REP:
    if v in keys: CERTS.append(('v2.31 Step 1', keys[v]))
    else:
        S = {n0: L2m.n0s, c: Um.c, W: Km.W}
        CERTS.append(('LP search', step1(v[0].subs(S), [(v[1].subs(S), v[2].subs(S))])))
print('certificates', [s for s, _ in CERTS], flush=True)
# ---- Lean output
MONO = ['[]'] + ['[' + ', '.join(['0'] * i + ['1']) + ']' for i in range(7)]
def lpoly4(e):
    e = sp.expand(e)
    if e == 0: return '[]'
    P = sp.Poly(e, n0, b_, c, W); out = []
    for mon, co in P.terms():
        ex = list(mon)
        while ex and ex[-1] == 0: ex.pop()
        out.append(f"({int(co)}, [{', '.join(map(str, ex))}])")
    return '[' + ', '.join(out) + ']'
def lpoly2(e):
    e = sp.expand(sp.sympify(e).subs(n0, n))
    if e == 0: return '[]'
    P = sp.Poly(e, n, W); out = []
    for mon, co in P.terms():
        ex = list(mon)
        while ex and ex[-1] == 0: ex.pop()
        out.append(f"({int(co)}, [{', '.join(map(str, ex))}])")
    return '[' + ', '.join(out) + ']'
O = ['/-', '  Phase 34: data of Step 1 of Proposition S139 (generated by converter/s139/gen_s139c1.py from the frozen v2.31', '  review directory; untrusted, every entry is checked by the kernel in S139Step1Check).', '-/',
     'import EnzymeLoadingLean.S88Fast', '', 'namespace EL.S139D', 'open EL EL.S88', '']
O.append('/-- the 23 starts (indices of TierDB.firstL) and the 29 last generators of Step 1 (indices of TierDB.lastL) -/')
O.append('def starts : List Nat := [' + ', '.join(map(str, STARTS)) + ']')
O.append('def lasts : List Nat := [' + ', '.join(str(k) for k in LASTS if k not in SPECIAL) + ']')
O.append('def splitStarts : List Nat := [' + ', '.join(map(str, SPLIT)) + ']')
for t, (v, (src, rec)) in enumerate(zip(REP, CERTS)):
    O.append(f'/-- cone vector {t} (polynomials in (a, b, c, W) with a = n0; certificate: {src}) -/')
    O.append(f'def cU{t} : UData := ⟨{lpoly4(v[0])}, {lpoly4(v[1])}, {lpoly4(v[2])}⟩')
    ents = []
    for todd in (0, 1):
        assert len(rec[todd]) == 8
        for mult in rec[todd]:
            D = 1
            for _, nu, de in mult: D = D * de // math.gcd(D, de)
            ents.append(f'({D}, [' + ', '.join(f'({gi // 8}, {nu * D // de}, {MONO[gi % 8]})' for gi, nu, de in mult) + '])')
    O.append(f'def cC{t} : List (Nat × List (Nat × Nat × Mono)) := [' + ', '.join(ents) + ']')
O.append('def cUs : List UData := [' + ', '.join(f'cU{t}' for t in range(6)) + ']')
O.append('def cCs : List (List (Nat × List (Nat × Nat × Mono))) := [' + ', '.join(f'cC{t}' for t in range(6)) + ']')
O.append('')
O.append('/-- triangles of the 12 cone vectors (j < 6: cone vector j; j ≥ 6: the mirror of cone vector j - 6), orientation -/')
O.append('def ctris : List (Nat × Nat × Nat × Bool) := [' + ', '.join(f'({i}, {j}, {k}, {"true" if o else "false"})' for i, j, k, o in TRI) + ']')
O.append('/-- (start, last, triangle) for the pairs of a common-ratio start with t_U ≠ 0 -/')
O.append('def uHint : List (Nat × Nat × Nat) := [' + ', '.join(f'({i}, {k}, {q})' for i, k, q in uH) + ']')
O.append('/-- (start, last) for the pairs of a common-ratio start with t_U = 0 -/')
O.append('def zHint : List (Nat × Nat) := [' + ', '.join(f'({i}, {k})' for i, k in zH) + ']')
O.append('/-- (start, last, triangle of the KU part, triangle of the PU part; 1000: the part has t_U = 0) for the split starts -/')
O.append('def sHint : List (Nat × Nat × Nat × Nat) := [' + ', '.join(f'({i}, {k}, {a}, {b})' for i, k, a, b in sH) + ']')
O.append('/-- start ratios: (start, (D, P1, P2) of the KU row, (D, P1, P2) of the PU row), polynomials in (n, W) with n = n0 -/')
O.append('def rHint : List (Nat × (Poly × Poly × Poly) × (Poly × Poly × Poly)) := [' + ', '.join(
    f'({i}, ({lpoly2(rK[0])}, {lpoly2(rK[1])}, {lpoly2(rK[2])}), ({lpoly2(rP[0])}, {lpoly2(rP[1])}, {lpoly2(rP[2])}))' for i, rK, rP in RH) + ']')
O.append('\nend EL.S139D\n')
open(os.path.join(LD, 'S139Step1Data.lean'), 'w').write('\n'.join(O))
print('written', flush=True)
