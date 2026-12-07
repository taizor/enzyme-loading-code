"""Level 2 after a rise at tier 0 (Lemma S138, Proposition S139): the two-variable first generators (point starts), the
level-2 columns of the last generators, the pairs (t_f, t_U, KP part), conversion to the region variables of lib/uparts.py
(n_0 = 1 + N0, n_L = c) and of lib/deadparts.py (tau variables), and sided bounds without the U-DIAG refinement (Lemma S138
(b): only F_t is propagated from a point start).

Rows (Lemma S93): a level-2 left vector has the law rows KU, PU, KP, each (kt, pt, kp) with leads kappa = (kt, pt) and
kappa_perp = (-pt, kt). The KU and PU leads never change and kp = kappa_perp . Y with Y the U ratio. The value against a last
column G (9 entries, the same order) is t_f + t_U . Y + (KP row) . (q_l, q_k), t_f = leads . (G_1, G_2, G_4, G_5),
t_U = G_3 kappa_U_perp + G_6 kappa_P_perp, q_l = (G_7, G_8), q_k = G_9."""
import json, os
import flint
import sympy as sp
import core_d as K
import uparts as U
import deadparts as D

R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
n, W = K.n, K.W
n0s = sp.Symbol('n0', positive=True)
ROWS = ('KU', 'PU', 'KP')


def perp(row):
    return (-row[1], row[0])


def starts(db, gc):
    """{id: {'KU': (kt, pt, kp) or None, 'PU': ..., 'KP': ...}} for the 23 two-variable first generators (symbols n0, W)"""
    FG = set(gc['types']['first']['generators'])
    out = {}
    for r in db['types']['first']:
        if r['id'] in FG and K.ncols(r) == 2:
            E = K.s53(r)
            v = [sp.expand(sp.sympify(E.get(('001001', s), 0)).subs(n, n0s)) for s in K.L2]
            out[r['id']] = {nm: (tuple(v[3 * i:3 * i + 3]) if any(e != 0 for e in v[3 * i:3 * i + 3]) else None) for i, nm in enumerate(ROWS)}
    return out


def lastcols(db, gc):
    """{id: 9 level-2 entries into the final state} of the 33 last generators with a level-2 column (symbols c = n_L, W)"""
    G = set(gc['types']['last']['generators'])
    return {i: [sp.expand(sp.sympify(e).subs(n, U.c)) for e in v] for i, v in K.last_cols(db, G)}


def pair(st, col, split):
    """t_f, the list of U coefficient vectors (one, or two for a split start: the KU and the PU part), q_l, q_k"""
    tf = sp.Integer(0)
    tU = []
    for i, nm in enumerate(('KU', 'PU')):
        row = st[nm]
        if row is None:
            continue
        tf += row[0] * col[3 * i] + row[1] * col[3 * i + 1]
        p = perp(row)
        tU.append((sp.expand(col[3 * i + 2] * p[0]), sp.expand(col[3 * i + 2] * p[1])))
    if not split:
        tU = [(sp.expand(sum(x[0] for x in tU)), sp.expand(sum(x[1] for x in tU)))] if tU else []
    tU = [x for x in tU if x != (0, 0)]
    return sp.expand(tf), tU, (col[6], col[7]), col[8]


def to_region(e, fb, fc, fW, n0f, one):
    """sympy polynomial in n0, c, W -> region polynomial (n_0 = n0f, c = fc, W = fW)"""
    P = sp.Poly(sp.expand(e), n0s, U.c, W)
    r = 0 * one
    for mon, co in P.terms():
        t = one * flint.fmpq(int(sp.numer(co)), int(sp.denom(co)))
        for base, k in zip((n0f, fc, fW), mon):
            if k:
                t = t * base ** k
        r = r + t
    return r


def pieces_nd(d1, d2, X, Z, par):
    """the 8 pieces of lib/uparts.pieces with the one-sign bound (X or X - 1) M (Lemma S138 (b), no U-DIAG)"""
    out = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            m1, m2 = s1 * d1, s2 * d2
            for big in (0, 1):
                M, m = (m1, m2) if big == 0 else (m2, m1)
                if s1 * s2 < 0:
                    cb = s1 if big == 0 else s2
                    larger = (cb > 0) if par == 0 else not (cb > 0)
                    bnd = X * M + Z * m if larger else (X - 1) * M + (Z + 1) * m
                else:
                    larger = (s1 > 0) if par == 0 else not (s1 > 0)
                    bnd = M * (X if larger else X - 1)
                out.append((f'{"+" if s1 > 0 else "-"}{"+" if s2 > 0 else "-"}{big}', bnd, [m1, m2, M - m]))
    return out


def fside(v, X, Z, prevodd):
    """F_{tau-1}(v) on a piece: v = ((sign, magnitude), (sign, magnitude)), magnitudes ordered by big (Lemma S138 (b))"""
    (s1, m1), (s2, m2), big = v
    M, m = (m1, m2) if big == 0 else (m2, m1)
    par = 1 if prevodd else 0
    if s1 * s2 < 0:
        cb = s1 if big == 0 else s2
        larger = (cb > 0) if par == 0 else not (cb > 0)
        return X * M + Z * m if larger else (X - 1) * M + (Z + 1) * m
    larger = (s1 > 0) if par == 0 else not (s1 > 0)
    return M * (X if larger else X - 1)


def neg(v):
    (s1, m1), (s2, m2), big = v
    return ((-s1, m1), (-s2, m2), big)


def vmax(v):
    """max(v_1, v_2) on the piece"""
    (s1, m1), (s2, m2), big = v
    if s1 > 0 and s2 > 0:
        return m1 if big == 0 else m2
    if s1 < 0 and s2 < 0:
        return -(m2 if big == 0 else m1)
    return m1 if s1 > 0 else m2


def vdiff(v):
    """|v_1 - v_2| on the piece"""
    return vmax(v) + vmax(neg(v))


def stopvals(v, X, Z, prevodd, off=None):
    """DEAD2 stop at a tier with chain direction v, without the factor n_tau: the X letters give |v_1 - v_2|,
    F(v) + max(v_1, v_2), F(-v) + max(-v_1, -v_2), 0; off = i: a C1 (i = 0) or FC (i = 1) stop adds v_i"""
    out = [vdiff(v), fside(v, X, Z, prevodd) + vmax(v), fside(neg(v), X, Z, prevodd) + vmax(neg(v))]
    if off is not None:
        (s1, m1), (s2, m2), big = v
        o = s1 * m1 if off == 0 else s2 * m2
        out += [x + o for x in out]
    return out


def dpieces(d1, d2):
    """the 8 pieces of the cut direction d = -t_U: (piece name, v, constraints)"""
    out = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            for big in (0, 1):
                m1, m2 = s1 * d1, s2 * d2
                out.append((f'{"+" if s1 > 0 else "-"}{"+" if s2 > 0 else "-"}{big}', ((s1, m1), (s2, m2), big),
                            [m1, m2, (m1 - m2) if big == 0 else (m2 - m1)]))
    return out


def dead_chains_cut(f, fa, fb, todd, v, tau0, off):
    """DEAD2 chains ended at the cut L - 1 (direction v there, -v at L - 2): from tau = 0 (a start without a KP row, G_0 <=
    n_0 |v_1 - v_2|; Lambda = Pi_{1..T}, the same-parity tiers of 1..T carry vmax(-v), the others vmax(v)), from the stops
    on L - 2 (direction -v) and on L - 1 (direction v)"""
    import cut1 as C1
    (X2, Z2, P2), _ = C1.levels(f, fa, fb, todd)
    pos, ng = vmax(v), vmax(neg(v))
    ext = lambda C: (fb + 1) * ((fa + 1) * C + fa * pos) + fb * ng
    out = []
    if tau0:
        Lam0 = 1 + U.S0 + U.S1
        Es, Eo = (U.S0, U.S1) if todd else (U.S1, U.S0)
        out.append(('tau=0', ext(Lam0 * (1 + U.N0) * vdiff(v) + Es * ng + Eo * pos)))
    for st in stopvals(neg(v), f['Xp'], f['Zp'], todd == 1, off):          # tier L - 2 = T + 1; previous tier T
        out.append(('tau=L-2', (fb + 1) * fa * st + fb * ng))
    for st in stopvals(v, X2, Z2, todd == 0, off):                         # tier L - 1; previous tier L - 2
        out.append(('tau=L-1', fb * st))
    return out


def dead_chains_tau(f2, fa2, fb2, todd, tauodd, v, off):
    """DEAD2 chains from a stop on 1 <= tau <= T (tau variables): direction v at tau iff tau has the parity of T"""
    vt = v if tauodd == todd else neg(v)
    Zm1 = 2 * f2['Pim1'] - 1 - f2['Xm1']                                    # X + Z = 2 Pi - 1 (sided invariants)
    pos, ng = vmax(v), vmax(neg(v))
    return [(f'tau{tauodd}', (fb2 + 1) * ((fa2 + 1) * (f2['Lam'] * f2['nu'] * st + D.E1 * ng + D.E2 * pos) + fa2 * pos) + fb2 * ng)
            for st in stopvals(vt, f2['Xm1'], Zm1, tauodd == 0, off)]


def to_tau(e, fb, fc, fW, n0f):
    return to_region(e, fb, fc, fW, n0f, D.one2)


SPLIT = ('first-017', 'first-018', 'first-021', 'first-022')


def kp_sources(st):
    """(name, lower bound of ||lead||_inf) of the KP row at the cut: carried from the start, entered by FC (KU), by C1 (PU)"""
    out = []
    if st['KP'] is not None:
        kt, pt, _ = st['KP']
        out.append(('start', kt if kt != 0 else -pt))      # the start leads are (kt, -kt), (0, -pt) or (kt, 0): |.| of a component
    if st['KU'] is not None:
        out.append(('FC', st['KU'][0]))
    if st['PU'] is not None:
        out.append(('C1', st['PU'][1]))
    return out
