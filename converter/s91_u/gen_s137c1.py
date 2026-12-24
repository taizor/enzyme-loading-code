"""Phase 33: data of (C1) at the cut L - 1 for the 42 level-1 last generators (Proposition S137).

    python3 -I converter/s91_u/gen_s137c1.py <review dir of v2.31> <EnzymeLoadingLean dir>

Reduction.  The 22 U parts with a (C1) certificate in certificates/s137_cert.json.gz and the 32 alive vectors of the
8 coupled generators (u + (k_1 - s s_c, 0, 0), s = +-1, both rows) all lie in the cone of 9 vectors and e_f: 8 of the
U parts and one alive vector.  Only these 9 carry certificates (16 each, copied from v2.31: the 'c1' certificate of the
U part, the 'alive' certificate of the coupled row; an alive certificate of s_f - bnd + k_1 - absp(s_c) also certifies
s_f - bnd + k_1 -+ s_c, the difference having nonnegative coefficients).  Every other vector gets a triangle of the 10
cone vectors (Cramer numerators, checked by the kernel on Dom).  For the dead coupled U parts the index of the larger
component (checked: u_big - u_small, u_small, s_f x - u_big z^2 >= 0 with x = (c + 1)(W + 2) - 1, z = W + 1).
Nothing here is trusted.
"""
import gzip, json, math, sys, os, itertools
REV, LD = sys.argv[1:3]
import sympy as sp
c, W = sp.symbols('c W')
A_, B_, C_, w_ = sp.symbols('A B C w')
cc = json.load(gzip.open(REV + '/certificates/s137_cert.json.gz', 'rt'))
loc = {'c': c, 'W': W}
T = {k: [sp.expand(sp.sympify(x, locals=loc)) for x in k.split('|')] for k in cc}
ids = {k: [int(s.split('-')[1]) for s in cc[k]['ids']] for k in cc}
GEN = [26, 27, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 48, 50, 52, 53, 54, 60, 61, 62, 63, 64, 65,
       67, 69, 110, 111, 113, 117, 136, 141, 190, 191, 193, 197, 215, 218]
keyOf = {}
for k in cc:
    for i in ids[k]:
        keyOf[i] = k
assert sorted(keyOf) == sorted(GEN), sorted(keyOf)
# Dom: a = 1 + A, b = 1 + B, c = 1 + C, W = 2 b (c + 2)(a + 1) + b c - 1 + w
SUB = {c: 1 + C_, W: 2 * (1 + B_) * (3 + C_) * (2 + A_) + (1 + B_) * (1 + C_) - 1 + w_}
def dom(e):
    P = sp.Poly(sp.expand(e.subs(SUB, simultaneous=True)), A_, B_, C_, w_)
    return P
def nonneg(e):
    if e == 0: return True
    return all(x >= 0 for x in dom(e).coeffs())
def pos(e):
    if e == 0: return False
    P = dom(e)
    return all(x >= 0 for x in P.coeffs()) and P.coeff_monomial(1) > 0
ef = (sp.Integer(1), sp.Integer(0), sp.Integer(0))
def alive_vecs(t):
    out = []
    for (sc, k1, k2) in ((t[3], t[4], t[5]), (t[6], t[8], t[7])):
        for sg in (1, -1):
            out.append((sp.expand(t[0] + k1 - sg * sc), t[1], t[2]))
    return out
# the 9 cone vectors (found by greedy elimination, see the notes of Phase 33); each with its certificate source
c1keys = [k for k in cc if cc[k]['c1'] is not None]
coupled = [k for k in cc if cc[k]['c1'] is None and any(e != 0 for e in T[k][0:3])]
need = {}
for k in c1keys: need.setdefault(tuple(T[k][0:3]), ('c1', k, None))
for k in coupled:
    for j, v in enumerate(alive_vecs(T[k])):
        need.setdefault(v, ('alive', k, j // 2))
BASE = [((W**2 + 2*W + 1, 0, W*c + c)), (W**2 + 2*W + 1, W*c + c, 0), (W**2 + W*c + 2*W + c + 1, W*c + c, W*c + c),
        (W**2 - W*c + 2*W + c**2 - c + 1, -W*c + W + c**2 - c + 1, W + c**2 - c + 1),
        (W**2 - W*c + 2*W + c**2 - c + 1, W + c**2 - c + 1, -W*c + W + c**2 - c + 1),
        (W**2 - W*c + 2*W - c + 1, -W*c - c, -W*c - c), (W**2 - W*c + 2*W - c + 1, -W*c - c, 0),
        (W**2 - W*c + 2*W - c + 1, 0, -W*c - c)]
BASE = [tuple(sp.expand(x) for x in v) for v in BASE]
# the alive base vector: the one alive vector outside the cone of the 8 U parts and e_f, kept by the elimination
BASE.append(tuple(sp.expand(x) for x in (2*W**2 + W*c + 3*W + c + 1, W*c + W + c + 1, W*c + W + c + 1)))
assert all(v in need for v in BASE), 'base vector without a certificate source'
CONE = BASE + [ef]
def det3(x, y, z):
    return sp.expand(sp.Matrix([list(x), list(y), list(z)]).det())
TRI = []; triIdx = {}; Dcache = {}
def tri_for(v):
    for (i, j, k) in itertools.combinations(range(len(CONE)), 3):
        if (i, j, k) not in Dcache:
            D = det3(CONE[i], CONE[j], CONE[k])
            Dcache[(i, j, k)] = 1 if pos(D) else (-1 if pos(-D) else 0)
        o = Dcache[(i, j, k)]
        if not o: continue
        ns = [det3(v, CONE[j], CONE[k]), det3(CONE[i], v, CONE[k]), det3(CONE[i], CONE[j], v)]
        if all(nonneg(o * x) for x in ns):
            key = (i, j, k, o > 0)
            if key not in triIdx: triIdx[key] = len(TRI); TRI.append(key)
            return triIdx[key]
    return None
uH = []; aH = []; dH = []
for g in GEN:
    k = keyOf[g]; t = T[k]
    if all(e == 0 for e in t[0:3]):
        continue
    if cc[k]['c1'] is not None:
        q = tri_for(tuple(t[0:3])); assert q is not None, g
        uH.append((g, q))
    else:
        qs = [tri_for(v) for v in alive_vecs(t)]
        assert all(q is not None for q in qs), (g, qs)
        aH.append((g, qs))
        x = sp.expand((c + 1) * (W + 2) - 1); z = W + 1
        for big in (1, 2):
            sm = 3 - big
            if nonneg(t[big] - t[sm]) and nonneg(t[sm]) and nonneg(t[0] * x - t[big] * z**2):
                dH.append((g, big)); break
        else:
            raise AssertionError(('dead', g))
print('triangles', len(TRI), 'U hints', len(uH), 'alive hints', len(aH), 'dead hints', len(dH), flush=True)
# certificates of the 9 base vectors
MONO = ['[]'] + ['[' + ', '.join(['0'] * i + ['1']) + ']' for i in range(7)]
a_, b_ = sp.symbols('a b')
def lpoly(e):
    e = sp.expand(e)
    if e == 0: return '[]'
    P = sp.Poly(e, a_, b_, c, W)
    out = []
    for mon, co in P.terms():
        exn = list(mon)
        while exn and exn[-1] == 0: exn.pop()
        out.append(f"({int(co)}, [{', '.join(map(str, exn))}])")
    return '[' + ', '.join(out) + ']'
O = ['/-', '  Phase 33: the 9 cone vectors of (C1) at the cut L - 1 for the level-1 last generators, their certificates',
     '  (copied from certificates/s137_cert.json.gz of v2.31) and the cone hints (generated by',
     '  converter/s91_u/gen_s137c1.py; untrusted, every entry is checked by the kernel in S137C1Check).', '-/',
     'import EnzymeLoadingLean.S88Fast', '', 'namespace EL.S137D', 'open EL EL.S88', '']
for t_, v in enumerate(BASE):
    src, k, row = need[v]
    O.append(f'/-- cone vector {t_} ({src} certificate of {cc[k]["ids"]}{"" if row is None else f", row {row}"}) -/')
    O.append(f'def cU{t_} : UData := ⟨{lpoly(v[0])}, {lpoly(v[1])}, {lpoly(v[2])}⟩')
    ents = []
    for todd in (0, 1):
        cs = cc[k]['c1'][todd] if src == 'c1' else cc[k]['alive'][todd][row]
        assert len(cs) == 8
        for mult in cs:
            D = 1
            for _, nu, de in mult: D = D * de // math.gcd(D, de)
            ents.append(f'({D}, [' + ', '.join(f'({gi // 8}, {nu * D // de}, {MONO[gi % 8]})' for gi, nu, de in mult) + '])')
    O.append(f'def cC{t_} : List (Nat × List (Nat × Nat × Mono)) := [' + ', '.join(ents) + ']')
O.append('def cUs : List UData := [' + ', '.join(f'cU{t_}' for t_ in range(len(BASE))) + ']')
O.append('def cCs : List (List (Nat × List (Nat × Nat × Mono))) := [' + ', '.join(f'cC{t_}' for t_ in range(len(BASE))) + ']')
O.append('')
O.append('/-- triangles (cone vectors i, j, k; 9 = e_f; orientation) -/')
O.append('def ctris : List (Nat × Nat × Nat × Bool) := [' + ', '.join(f'({i}, {j}, {k}, {"true" if o else "false"})' for i, j, k, o in TRI) + ']')
O.append('/-- (generator, triangle of its U part) for the generators with a (C1) certificate in v2.31 -/')
O.append('def uHint : List (Nat × Nat) := [' + ', '.join(f'({g}, {q})' for g, q in uH) + ']')
O.append('/-- (generator, triangles of the alive vectors: K row s = +1, -1, P row s = +1, -1) for the coupled generators -/')
O.append('def aHint : List (Nat × List Nat) := [' + ', '.join(f'({g}, {qs})' for g, qs in aH) + ']')
O.append('/-- (generator, index 1 or 2 of the larger U component) for the dead coupled generators -/')
O.append('def dHint : List (Nat × Nat) := [' + ', '.join(f'({g}, {b})' for g, b in dH) + ']')
O.append('\nend EL.S137D\n')
open(os.path.join(LD, 'S137C1Data.lean'), 'w').write('\n'.join(O))
print('written', flush=True)
