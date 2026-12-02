"""v2.9 (P143 / Proposition S121): the kind-(d) core tails built from the certified letter database, independently of
code/. All letters are taken in the sign convention of Theorem S53 (to_s53 of research/TIER_LETTER_DATABASE.json); tails
(level-1 rows against the final state) are the same in both conventions (D = 1 on level 1 and on the final state).

Level-1 states (Lemma S61): U = (f, e1, e2), K = (c, d1, d2), P = (p, q1, q2); level-2 states: law pairs KU, PU, KP times
row pairs kt, pt, kp (Lemma S62). A right vector at a cut is indexed by the states of that cut; a letter M acts by
r -> M r with M[i, k] the entry from state i to state k.

Symbols: a = n_j (rise tier), m = n_{j+1}, c = n_L, W, (G, V1, V2) the similarity of the alternating carrier word on tiers
j + 2, ..., L - 1, T1 = theta_{j+1} (the KP box), R1 = rho_{j+1}.
"""
import json, os, itertools
import sympy as sp
import letters as L

R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
n, W = L.n, L.W
a, c, m, G, V1, V2, T1, R1 = sp.symbols('a c m G V1 V2 T1 R1')
SYMS = (a, c, W, m, G, V1, V2, T1, R1)
L1 = ['001001', '001100', '001010', '100001', '100100', '100010', '010001', '010100', '010010']
RP = ['101', '011', '110']
L2 = [lp[0] + lp[1] + lp[2] for lp in RP]
L2 = [lp + r for lp in RP for r in RP]          # KU, PU, KP x kt, pt, kp
FOUR = ('X:10/01', 'X:10/00', 'C1:10/00', 'FC:10/01')   # the non-C0 letters of Proposition S121 (g = -n, an offset -n)
ALT = ('C0:10/00', 'C0:10/01')                          # the background carriers A, B (g = -(n+1), offsets (0,-n), (-n,0))


def load_db():
    return json.load(open(os.path.join(R_, 'research', 'TIER_LETTER_DATABASE.json')))


def s53(r):
    out = {}
    for x, y, t in r['entries']:
        out[(x, y)] = L.gauge(tuple(map(int, x))) * L.gauge(tuple(map(int, y))) * L.terms_expr(t)
    return out


def ncols(r):
    return sum(int(p) for _, p in r['provenance'][0][0])


def name(r):
    return sorted({vl[0][0] + ':' + '/'.join(''.join(map(str, cc)) for cc in ch) for vl, ch in r['provenance']})


def block(E, rows, cols):
    return sp.Matrix(len(rows), len(cols), lambda i, k: E.get((rows[i], cols[k]), 0))


def singles(db):
    """{name: (g, a, b, level-1 9x9 block, level-2 9x9 block)} of the 28 single-variable middle letters (symbols n, W)"""
    out = {}
    for r in db['types']['mid']:
        if ncols(r) != 1:
            continue
        E = s53(r)
        U = block(E, L1[:3], L1[:3])
        for nm in name(r):
            out[nm] = (sp.expand(U[1, 1]), sp.expand(U[0, 1]), sp.expand(U[0, 2]), block(E, L1, L1), block(E, L2, L2), r['id'])
    return out


def rises(db, gens):
    """level-1 -> level-2 blocks of the two-column middle generator letters (symbol n)"""
    out = []
    for r in db['types']['mid']:
        if r['id'] in gens and ncols(r) == 2:
            M = block(s53(r), L1, L2)
            if any(e != 0 for e in M):
                out.append((r['id'], M))
    return out


def last_cols(db, gens):
    """level-2 columns into the final state of the last generator letters (symbols n, W)"""
    out = []
    for r in db['types']['last']:
        if r['id'] not in gens:
            continue
        E = s53(r)
        v = [sp.expand(E.get((s, '111111'), 0)) for s in L2]
        if any(e != 0 for e in v):
            out.append((r['id'], v))
    return out


def Dmap(g, v1, v2, x):
    """the similarity action on a KU or PU part (kt, pt, kp): (lambda + rho (V2, -V1), G rho)"""
    return [x[0] + x[2] * v2, x[1] - x[2] * v1, g * x[2]]


def dead(col, g, v1, v2):
    out = [sp.Integer(0)] * 9
    for off in (0, 3):
        if any(e != 0 for e in col[off:off + 3]):
            out[off:off + 3] = Dmap(g, v1, v2, col[off:off + 3])
    return out


def generators_d(cols, sing):
    """kind (d) of Lemma S99 with the letter l on tier j + 1 in FOUR and the alternating word on tiers j + 2..L - 1:
    D_l D_{G,V} c_dead + rho c_kp e_l(zeta), zeta at the four corners (+-T1, +-T1) of the KP box (exits only)"""
    out = []
    for ci, cv in cols:
        cv = [sp.sympify(e).subs(n, c) for e in cv]
        if all(e == 0 for e in cv[:6]) or all(e == 0 for e in cv[6:]):
            continue
        u0 = dead(cv, G, V1, V2)
        for nm in FOUR:
            gg, aa, bb = (sp.sympify(x).subs(n, m) for x in sing[nm][:3])
            u = dead(u0, gg, aa, bb)
            if nm[:2] in ('FC', 'C1'):
                for s1, s2 in itertools.product((1, -1), repeat=2):
                    z1, z2 = s1 * T1, s2 * T1; e = [sp.Integer(0)] * 9; r0 = R1 * cv[8]
                    if nm[:2] == 'FC':
                        e[0:3] = [r0 * (z1 + bb + W), r0 * (z2 - aa), r0 * gg]
                    else:
                        e[3:6] = [r0 * (-z1 - bb), r0 * (-z2 + aa + W), -r0 * gg]
                    out.append(((ci, nm, s1, s2), [sp.expand(x + y) for x, y in zip(u, e)]))
            else:
                out.append(((ci, nm), [sp.expand(x) for x in u]))
    return out


# ---------------------------------------------------------------- the coefficient tests of (C2) and (C3)
def domain(mode):
    """the three regions of Propositions S109 and S121 in the variables (A, N1, N2, N3, C, M, w) >= 0:
    n_j = 1 + A, n_{j+1} = 1 + N1, the first two tiers of the alternating word 1 + N2, 1 + N3, n_L = 1 + C,
    P'' = (n2 + 1)(n3 + 1)(1 + M), P = (n_{j+1} + 1) P'', W + 1 = (lower bound) + w.
    gen  (X_{j-1} >= 4):   W + 1 >= 4 (n_L + 1) P n_j;  test W QQ lead - 2 QQ |i1| - 3 (W + 1) |i2|, QQ = (n_L + 1) P n_j
    j1n1 (j = 1, n_0 = 1): W + 1 >= P n_j (3 n_L + 4); Pi_1 = 2: test W lead - 2 |i1| - 6 |i2|
    j1n2 (j = 1, n_0 = 2): W + 1 >= P n_j (4 n_L + 6); Pi_1 = 3: test W lead - 2 |i1| - 9 |i2|"""
    import flint
    C2 = flint.fmpz_mpoly_ctx.get(('A', 'N1', 'N2', 'N3', 'C', 'M', 'w'), 'lex')
    A_, N1, N2, N3, C_, M_, w = C2.gens()
    mm, n2, n3, av, cv = 1 + N1, 1 + N2, 1 + N3, 1 + A_, 1 + C_
    P2 = (n2 + 1) * (n3 + 1) * (1 + M_)
    P = (mm + 1) * P2
    Wd = {'gen': 4 * (cv + 1) * P * av, 'j1n1': P * av * (3 * cv + 4), 'j1n2': P * av * (4 * cv + 6)}[mode] - 1 + w
    QQ = (cv + 1) * P * av
    if mode == 'gen':
        coef = (Wd * QQ, 2 * QQ, 3 * (Wd + 1))
    else:
        Pi = 2 if mode == 'j1n1' else 3
        coef = (Wd, C2.from_dict({(0,) * 7: 2}), C2.from_dict({(0,) * 7: 3 * Pi}))
    # Lemma S108: G = sigma P'', V = (sigma p, -sigma q) or (-sigma q, sigma p), p + q = P'' - 1, p in [plo, phi]
    plo = n2 * (n3 + 1) * (1 + M_)
    phi = P2 - 1 - n3 * (1 + M_)
    sims = []
    for sg in (1, -1):
        for p_ in (plo, phi):
            q_ = P2 - 1 - p_
            sims += [(sg * P2, sg * p_, -sg * q_), (sg * P2, -sg * q_, sg * p_)]
    Dn = Wd - n2 + 1                       # theta_{j+1} <= (n2 + 1) / Dn
    RBm = (Wd - n2 + 1) * (Wd - n3 + 1)    # rho_{j+1} >= RBm
    one = C2.from_dict({(0,) * 7: 1})
    return dict(ctx=C2, subs=(av, cv, Wd, mm), coef=coef, sims=sims, hn=n2 + 1, hd=Dn, lows=[None, one, Dn, RBm],
                lowfacts=dict(Dn_minus_1=Dn - 1, RBm_minus_Dn=RBm - Dn, Wd_minus_n3=Wd - n3, P2_minus_1_minus_phi_plus_plo=phi - plo,
                              plo=plo, q_at_phi=P2 - 1 - phi))


def tails(db, mid_gens, last_gens):
    """(single letters, rise letters, last columns, kind-(d) generators, tails [(gen label, rise id, 9-vector)])"""
    S = singles(db)
    R = rises(db, set(mid_gens))
    Cl = last_cols(db, set(last_gens))
    Gs = generators_d(Cl, S)
    out = []
    for gl, g in Gs:
        gv = sp.Matrix(g)
        for rid, M in R:
            t = (M.subs(n, a) * gv).applyfunc(sp.expand)
            if any(e != 0 for e in t):
                out.append((gl, rid, list(t)))
    return S, R, Cl, Gs, out


CTX9 = None


def ctx9():
    global CTX9
    if CTX9 is None:
        import flint
        CTX9 = flint.fmpz_mpoly_ctx.get(tuple(map(str, SYMS)), 'lex')
    return CTX9


def to_flint(e):
    C = ctx9()
    if e == 0:
        return C.from_dict({})
    return C.from_dict({tuple(int(v) for v in mo): int(k) for mo, k in sp.Poly(e, *SYMS).terms()})


def row_sets(tl):
    """distinct nonzero K rows (c, d1, d2) and P rows (p, q1, q2) as flint triples, sorted by their string form"""
    K, P = {}, {}
    for gl, rid, t in tl:
        for D_, sl in ((K, slice(3, 6)), (P, slice(6, 9))):
            r = t[sl]
            if any(e != 0 for e in r):
                f = tuple(to_flint(e) for e in r)
                D_.setdefault(tuple(str(x) for x in f), f)
    return [K[k] for k in sorted(K)], [P[k] for k in sorted(P)]


def mirror_row(f):
    """Lemma S72 on a P row (p, q1, q2): the K row (c, d1, d2) = (p, q2, q1) with V1 and V2 exchanged"""
    C = ctx9()
    g = C.gens()
    sw = (g[0], g[1], g[2], g[3], g[4], g[6], g[5], g[7], g[8])
    p, q1, q2 = (x.compose(*sw, ctx=C) for x in f)
    return (p, q2, q1)
