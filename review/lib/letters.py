"""C3C (v2.8): tier letters of the 20-state transfer of Theorem 25, generated from the exterior transfer of
notes/EXTERIOR_TRANSFER_THEOREM.md and the column templates derived from the kernel (notes/POSITION_HULL_LEMMA.md).
Nothing under code/ is imported.

Local bases (in the global orders of the transfer theorem): laws Up < U < K < P, rows Pp < Pt < zK < zP (Up = U_{t-1},
U = U_t, Pp = P_{t-1}, Pt = P_t or Q on the last tier). Routes: first tier [K]; middle and last tiers [upstream top form
(law Up, row Pp), K]. Variable kinds: X (a non-top form), C0, C1 (complexes of route 0, 1), FC (complex of P),
uK, uP (free parts of K and P, first tier), uT (free part of the tier's top form, first and middle tiers).

Column templates (derived and checked against the kernel by check_templates):
  form at position y:   law U;          row Pt + sum_r (y_r - kappa_r)(z_r - zP)     [last tier: Q - Pp + sum_r y_r (z_r - zP)]
  complex of route r:   own  law U + L_r, row form-row(y) + z_r;   carrier law L_r, row z_r, factor W
  complex of P:         own  law U + P,   row form-row(y) + zP;    carrier law P,   row zP,  factor W
  uK: law K, row zK;  uP: law P, row zP;  uT: law U, row Pt.
A letter is the operator of one tier on the 20 states for one local monomial (a multiset of variables): the sum over the
ways of giving each occurrence a column (a variable of power 2 uses its own and its carrier column) of the wedge of the
columns, followed by the contraction of Up, Pp (middle, last). States are written as bits (k, p, u; z_k, z_p, pi) as in
Lemma S52; the incoming state of the first tier is (0,0,1; 0,0,1) (a virtual Up, Pp).
"""
import itertools
import sympy as sp

LAWS = ['Up', 'U', 'K', 'P']
ROWS = ['Pp', 'Pt', 'zK', 'zP']
KINDS = {'first': ['X', 'C0', 'FC', 'uK', 'uP', 'uT'], 'mid': ['X', 'C0', 'C1', 'FC', 'uT'], 'last': ['X', 'C0', 'C1', 'FC']}
UNIQ = {'X', 'uK', 'uP', 'uT'}
STATES = [s for s in itertools.product((0, 1), repeat=6) if s[0] + s[1] + s[2] == s[3] + s[4] + s[5]]
INIT, FINAL = (0, 0, 1, 0, 0, 1), (1, 1, 1, 1, 1, 1)
W, n = sp.symbols('W n')


def routes(typ):
    return [('K', 'zK')] if typ == 'first' else [('Up', 'Pp'), ('K', 'zK')]


def form_row(typ, y, kap):
    row = {'Pt': sp.Integer(1)}
    R = routes(typ)
    if typ == 'last':
        row['Pp'] = row.get('Pp', 0) - 1
        for r, (_, z) in enumerate(R):
            row[z] = row.get(z, 0) + y[r]; row['zP'] = row.get('zP', 0) - y[r]
    else:
        for r, (_, z) in enumerate(R):
            row[z] = row.get(z, 0) + y[r] - kap[r]; row['zP'] = row.get('zP', 0) - (y[r] - kap[r])
    return row


def columns(typ, kind, y=None, kap=None):
    """[(law dict, row dict, factor)]: the own column first, then the carrier column (complexes only)"""
    if kind == 'uK':
        return [({'K': 1}, {'zK': 1}, 1)]
    if kind == 'uP':
        return [({'P': 1}, {'zP': 1}, 1)]
    if kind == 'uT':
        return [({'U': 1}, {'Pt': 1}, 1)]
    fr = form_row(typ, y, kap)
    if kind == 'X':
        return [({'U': 1}, fr, 1)]
    if kind == 'FC':
        lk, zk = 'P', 'zP'
    else:
        lk, zk = routes(typ)[int(kind[1])]
    own = dict(fr); own[zk] = own.get(zk, 0) + 1
    return [({'U': 1, lk: 1}, own, 1), ({lk: 1}, {zk: 1}, W)]


def _wedge(key, vec, order):
    out = []
    for b, c in vec.items():
        if c == 0 or b in key:
            continue
        i = order.index(b)
        sgn = (-1) ** sum(1 for k in key if order.index(k) > i)
        out.append((tuple(sorted(key + (b,), key=order.index)), sgn * c))
    return out


def _wedge_all(key, vecs, order):
    cur = {key: sp.Integer(1)}
    for v in vecs:
        nxt = {}
        for k, c in cur.items():
            for k2, c2 in _wedge(k, v, order):
                nxt[k2] = nxt.get(k2, 0) + c * c2
        cur = nxt
    return cur


def state_in(s):
    laws = tuple(b for b, on in (('Up', s[2]), ('K', s[0]), ('P', s[1])) if on)
    rows = tuple(b for b, on in (('Pp', s[5]), ('zK', s[3]), ('zP', s[4])) if on)
    return tuple(sorted(laws, key=LAWS.index)), tuple(sorted(rows, key=ROWS.index))


def state_out(laws, rows):
    return (int('K' in laws), int('P' in laws), int('U' in laws), int('zK' in rows), int('zP' in rows), int('Pt' in rows))


def letter(typ, varlist):
    """varlist: [(kind, power, y, kappa)] (power 1 or 2; a power-2 variable is a complex). Returns {(si, so): expr}"""
    ins = [INIT] if typ == 'first' else STATES
    opts = []
    for kind, power, y, kap in varlist:
        cols = columns(typ, kind, y, kap)
        if power == 1:
            opts.append([[c] for c in cols])
        else:
            assert power == 2 and len(cols) == 2
            opts.append([cols])
    out = {}
    for si in ins:
        lk0, rk0 = ((), ()) if typ == 'first' else state_in(si)
        for choice in itertools.product(*opts):
            cols = [c for grp in choice for c in grp]
            fac = sp.Mul(*[c[2] for c in cols])
            Lw = _wedge_all(lk0, [c[0] for c in cols], LAWS)
            Rw = _wedge_all(rk0, [c[1] for c in cols], ROWS)
            for lk, lc in Lw.items():
                for rk, rc in Rw.items():
                    if len(lk) != len(rk):
                        continue
                    if typ != 'first':
                        if not lk or lk[0] != 'Up' or not rk or rk[0] != 'Pp':
                            continue
                        lk2, rk2 = lk[1:], rk[1:]
                    else:
                        lk2, rk2 = lk, rk
                    if any(b in ('Up',) for b in lk2) or any(b == 'Pp' for b in rk2):
                        continue
                    so = state_out(lk2, rk2)
                    if typ == 'last' and so != FINAL:
                        continue
                    key = (si, so)
                    out[key] = out.get(key, 0) + fac * lc * rc
    out = {k: sp.expand(v) for k, v in out.items()}
    return {k: v for k, v in out.items() if v != 0}


def monomials(typ, maxcols=4):
    """local monomials: multisets of variables; X and u's power <= 1; a complex has power 1 or 2; at most one complex of
    each kind has power 2 (one carrier column per enzyme); total number of columns <= maxcols"""
    kinds = KINDS[typ]
    cpx = [k for k in kinds if k not in UNIQ]
    out = []
    for size in range(0, maxcols + 1):
        for ms in itertools.combinations_with_replacement(kinds, size):
            from collections import Counter
            cnt = Counter(ms)
            if any(cnt[k] > 1 for k in UNIQ):
                continue
            # choose, for each complex kind with count c >= 2, whether its first variable is doubled (uses 2 columns)
            for dbl in itertools.product(*[(False, True) if cnt[k] >= 2 else (False,) for k in cpx]):
                vl = []
                for k in kinds:
                    c = cnt[k]
                    if not c:
                        continue
                    d = dict(zip(cpx, dbl)).get(k, False)
                    if d:                                   # c occurrences = one variable of power 2 + c - 2 of power 1
                        vl += [(k, 2)] + [(k, 1)] * (c - 2)
                    else:
                        vl += [(k, 1)] * c
                out.append(vl)
    return out


def corners(typ):
    return [(0,), (1,)] if typ == 'first' else [(0, 0), (1, 0), (0, 1)]


def symbolic_letter(typ, vl):
    m = 1 if typ == 'first' else 2
    kap = None if typ == 'last' else tuple(sp.Symbol(f'k{j}') for j in range(m))
    vars_ = []; groups = []
    for i, (kind, p) in enumerate(vl):
        if kind.startswith('u'):
            vars_.append((kind, p, None, kap)); continue
        y = tuple(sp.Symbol(f'y{i}_{j}') for j in range(m))
        groups.append(y); vars_.append((kind, p, y, kap))
    if kap is not None:
        groups.append(kap)
    return letter(typ, vars_), groups


def vertex_letters(typ, maxcols=4):
    """{canonical key: (letter at the vertex, provenance)}; each position block and kappa at a corner of n * triangle"""
    seen = {}
    for vl in monomials(typ, maxcols):
        M, groups = symbolic_letter(typ, vl)
        if not M:
            continue
        used = set().union(*[e.free_symbols for e in M.values()]) - {W}
        groups = [g for g in groups if any(s in used for s in g)]
        for ch in itertools.product(corners(typ), repeat=len(groups)):
            sub = {s: c * n for g, cc in zip(groups, ch) for s, c in zip(g, cc)}
            Lt = {k: sp.expand(v.subs(sub)) for k, v in M.items()}
            Lt = {k: v for k, v in Lt.items() if v != 0}
            if Lt:
                key = tuple(sorted((k, str(v)) for k, v in Lt.items()))
                if key not in seen:
                    seen[key] = (Lt, (tuple(vl), ch))
    return seen


def perm_sign(seq, order):
    """sign of the permutation sorting seq into the given order"""
    idx = [order.index(x) for x in seq]
    return (-1) ** sum(1 for i in range(len(idx)) for j in range(i + 1, len(idx)) if idx[i] > idx[j])


def gauge(s):
    """D(s) = sign of reordering the state's law and row coordinates from the ascending global order (U < K < P,
    Pt < zK < zP) to the order of Theorem S53 (K < P < U, zK < zP < Pt)"""
    laws = [b for b, on in (('U', s[2]), ('K', s[0]), ('P', s[1])) if on]
    rows = [b for b, on in (('Pt', s[5]), ('zK', s[3]), ('zP', s[4])) if on]
    return perm_sign(laws, ['K', 'P', 'U']) * perm_sign(rows, ['zK', 'zP', 'Pt'])


def to_s53(L):
    """the letter in the sign convention of Theorem S53: T_S53 = D T D"""
    return {(si, so): gauge(si) * gauge(so) * v for (si, so), v in L.items()}


def letter_laplace(typ, varlist):
    """the same letter by the tier factor of Lemma S52 (generalized Laplace expansion with the global inversion count),
    written without wedges: for incoming set I (subset of {Up, K, P}) and outgoing set O (subset of {U, K, P}) the tier
    uses the coordinates C = (O + {Up}) - I (I must lie in O + {Up}); the factor is (-1)^inv det(laws[:, C])
    det(rows[:, D]), inv = #{(c in I, c' in C): c > c'} on each side. Independent of _wedge; used as a cross-check."""
    ins = [INIT] if typ == 'first' else STATES
    opts = []
    for kind, power, y, kap in varlist:
        cols = columns(typ, kind, y, kap)
        opts.append([[c] for c in cols] if power == 1 else [cols])
    out = {}
    for si in ins:
        I_l, I_r = ((), ()) if typ == 'first' else state_in(si)
        for so in STATES:
            if typ == 'last' and so != FINAL:
                continue
            O_l = [b for b, on in (('U', so[2]), ('K', so[0]), ('P', so[1])) if on]
            O_r = [b for b, on in (('Pt', so[5]), ('zK', so[3]), ('zP', so[4])) if on]
            if typ != 'first':
                O_l = O_l + ['Up']; O_r = O_r + ['Pp']
            if not set(I_l) <= set(O_l) or not set(I_r) <= set(O_r):
                continue
            C = sorted(set(O_l) - set(I_l), key=LAWS.index)
            Dr = sorted(set(O_r) - set(I_r), key=ROWS.index)
            if len(C) != len(Dr):
                continue
            inv = sum(1 for c in I_l for c2 in C if LAWS.index(c) > LAWS.index(c2)) + \
                sum(1 for c in I_r for c2 in Dr if ROWS.index(c) > ROWS.index(c2))
            tot = 0
            for choice in itertools.product(*opts):
                cols = [c for grp in choice for c in grp]
                if len(cols) != len(C):
                    continue
                fac = sp.Mul(*[c[2] for c in cols])
                A = sp.Matrix([[c[0].get(b, 0) for b in C] for c in cols])
                B = sp.Matrix([[c[1].get(b, 0) for b in Dr] for c in cols])
                tot += fac * (A.det() if C else 1) * (B.det() if Dr else 1)
            tot = sp.expand((-1) ** inv * tot)
            if tot != 0:
                out[(si, so)] = tot
    return out


def gauge_closed(s):
    """closed form of the gauge: D(s) = (-1)^((j - 1)(u + pi)), j = k + p + u the degree of the state"""
    j = s[0] + s[1] + s[2]
    return (-1) ** ((j - 1) * (s[2] + s[5]))


def check_templates(ns):
    """C3A: every species of the Theorem 25 network with tier sizes ns has the law and row vectors of its template
    (symbolic in v and alpha), with positions y(T_i) = sum_{l < i} v_l, kappa = y(T_n), y(route complex at step i) =
    y(T_i) + (1 - alpha) v_i, y(P complex at step i) = y(T_i) + alpha v_i. Returns the number of species checked."""
    from transfer import theorem25, ring_rows
    from exact import check
    net = theorem25(ns)
    law_names, ring_names, Lr, Rr, eps = ring_rows(net, ns)
    T = len(ns); Lt = T - 1
    nchk = 0
    for t in range(T):
        typ = 'first' if t == 0 else ('last' if t == Lt else 'mid')
        enz_r = ['K'] if t == 0 else [f'T{t - 1}_{ns[t - 1]}', 'K']       # route order [Up, K]
        lmap = {f'U{t}': 'U', 'K': 'K', 'P': 'P'}
        rmap = {('Q' if t == Lt else f'P{t}'): 'Pt', 'zK': 'zK', 'zP': 'zP'}
        if t >= 1:
            lmap[f'U{t - 1}'] = 'Up'; rmap[f'P{t - 1}'] = 'Pp'
        vstep = [[net.v[f'{e}:T{t}_{i}'] for e in enz_r] for i in range(ns[t])]
        ypos = [[sum((vstep[l][r] for l in range(i)), sp.Integer(0)) for r in range(len(enz_r))] for i in range(ns[t] + 1)]
        kap = None if typ == 'last' else ypos[ns[t]]

        def local(i_sp):
            lv = {lmap[law_names[a]]: Lr[a, i_sp] for a in range(net.k) if Lr[a, i_sp] != 0}
            rv = {rmap[ring_names[b]]: sp.expand(Rr[i_sp, b]) for b in range(net.k) if sp.expand(Rr[i_sp, b]) != 0}
            check(set(lv) <= set(LAWS) and set(rv) <= set(ROWS), f'locality, tier {t}')
            if typ == 'last' and 'Pt' in rv:                    # Q' = Q + Pp
                rv['Pp'] = sp.expand(rv.get('Pp', 0) - rv['Pt'])
            return lv, {k: v for k, v in rv.items() if v != 0}

        def same(a, b):
            ks = set(a) | set(b)
            return all(sp.expand(a.get(k, 0) - b.get(k, 0)) == 0 for k in ks)
        for i in range(ns[t] + 1):
            s = f'T{t}_{i}'
            lv, rv = local(net.idx[s])
            if i == ns[t] and typ != 'last':
                (tl, tr, _), = columns(typ, 'uT')
            else:
                (tl, tr, _), = columns(typ, 'X', tuple(ypos[i]), kap)
            check(same(lv, tl) and same(rv, tr), f'template of form {s}')
            nchk += 1
            if i == ns[t]:
                continue
            for r, e in enumerate(enz_r):
                c = f'{e}:T{t}_{i}'
                y = tuple(ypos[i][k] + (1 - net.al[c]) * vstep[i][k] for k in range(len(enz_r)))
                (ol, orow, _), (cl, crow, _) = columns(typ, f'C{r}', y, kap)
                lv, rv = local(net.idx[c])
                check(same(lv, ol) and same(rv, orow), f'template of complex {c}')
                nchk += 1
            c = f'P:T{t}_{i + 1}'
            y = tuple(ypos[i][k] + net.al[c] * vstep[i][k] for k in range(len(enz_r)))
            (ol, orow, _), (cl, crow, _) = columns(typ, 'FC', y, kap)
            lv, rv = local(net.idx[c])
            check(same(lv, ol) and same(rv, orow), f'template of complex {c}')
            nchk += 1
    # carriers: the enzyme columns K, P (global) and the top forms as seen from the next tier
    for t in range(1, T):
        typ = 'last' if t == Lt else 'mid'
        top = f'T{t - 1}_{ns[t - 1]}'
        i_sp = net.idx[top]
        lv = {law_names[a]: Lr[a, i_sp] for a in range(net.k) if Lr[a, i_sp] != 0}
        rv = {ring_names[b]: sp.expand(Rr[i_sp, b]) for b in range(net.k) if sp.expand(Rr[i_sp, b]) != 0}
        check(lv == {f'U{t - 1}': 1} and rv == {f'P{t - 1}': 1}, f'carrier of route Up on tier {t}')
        nchk += 1
    for e, z in (('K', 'zK'), ('P', 'zP')):
        i_sp = net.idx[e]
        lv = {law_names[a]: Lr[a, i_sp] for a in range(net.k) if Lr[a, i_sp] != 0}
        rv = {ring_names[b]: sp.expand(Rr[i_sp, b]) for b in range(net.k) if sp.expand(Rr[i_sp, b]) != 0}
        check(lv == {e: 1} and rv == {z: 1}, f'carrier of {e}')
        nchk += 1
    return nchk


def letter_s53_text(typ, varlist):
    """the letter in the convention of Theorem S53, implemented from the text of its proof (i): local coordinates
    K < P < Up < U and zK < zP < Pp < Pt, the tier's coordinates sorted in this order, and the sign
    (-1)^(eps_L + eps_R + u + pi), eps_L = u_in #{new K, P} + p_in [new K] (rows alike), u, pi the outgoing U, Pt bits"""
    LO, RO = ['K', 'P', 'Up', 'U'], ['zK', 'zP', 'Pp', 'Pt']
    ins = [INIT] if typ == 'first' else STATES
    outs = [FINAL] if typ == 'last' else STATES
    opts = []
    for kind, power, y, kap in varlist:
        cols = columns(typ, kind, y, kap)
        opts.append([[c] for c in cols] if power == 1 else [cols])
    out = {}
    for si in ins:
        for so in outs:
            if any(si[a] and not so[a] for a in (0, 1, 3, 4)):
                continue
            lw = (['U'] if so[2] else []) + (['Up'] if typ != 'first' and not si[2] else [])
            rw = (['Pt'] if so[5] else []) + (['Pp'] if typ != 'first' and not si[5] else [])
            lw += [b for b, a in (('K', 0), ('P', 1)) if so[a] and not si[a]]
            rw += [b for b, a in (('zK', 3), ('zP', 4)) if so[a] and not si[a]]
            lc, rc = sorted(lw, key=LO.index), sorted(rw, key=RO.index)
            tot = 0
            for ch in itertools.product(*opts):
                cols = [c for g in ch for c in g]
                if len(cols) != len(lc) or len(cols) != len(rc):
                    continue
                A = sp.Matrix([[c[0].get(x, 0) for x in lc] for c in cols])
                B = sp.Matrix([[c[1].get(x, 0) for x in rc] for c in cols])
                tot += (A.det() if cols else 1) * (B.det() if cols else 1) * sp.Mul(*[c[2] for c in cols])
            tot = sp.expand(tot)
            if tot == 0:
                continue
            eL = si[2] * sum(c in ('K', 'P') for c in lc) + si[1] * ('K' in lc)
            eR = si[5] * sum(c in ('zK', 'zP') for c in rc) + si[4] * ('zK' in rc)
            out[(si, so)] = (-1) ** (eL + eR + so[2] + so[5]) * tot
    return out


def symbolic_vars(typ, vl):
    """the varlist of symbolic_letter (positions y{i}_{j}, kappa k{j})"""
    m = 1 if typ == 'first' else 2
    kap = None if typ == 'last' else tuple(sp.Symbol(f'k{j}') for j in range(m))
    return [(k, p, None if k.startswith('u') else tuple(sp.Symbol(f'y{i}_{j}') for j in range(m)), kap)
            for i, (k, p) in enumerate(vl)]


def poly_terms(e):
    """an integer polynomial in W, n as a sorted list [[deg_W, deg_n, coefficient]] (exact; for the JSON data)"""
    P = sp.Poly(sp.expand(e), W, n)
    out = []
    for (a, b), c in P.terms():
        check_int = sp.Integer(c)
        assert check_int == c
        out.append([int(a), int(b), int(c)])
    return sorted(out)


def terms_expr(tl):
    return sp.Add(*[sp.Integer(c) * W ** a * n ** b for a, b, c in tl])


def sbits(s):
    return ''.join(map(str, s))


def canon(Lt):
    """canonical form of a letter: sorted ((s_in, s_out), terms)"""
    return tuple(sorted((sbits(si) + '>' + sbits(so), tuple(map(tuple, poly_terms(v)))) for (si, so), v in Lt.items()))


def vertex_letters_full(typ, maxcols=4):
    """(letters {canonical key: letter}, provenance {key: [(monomial, corners)]}, zero monomials, zero corner choices)"""
    lets, prov, zero_mon, zero_corner = {}, {}, [], 0
    for vl in monomials(typ, maxcols):
        M, groups = symbolic_letter(typ, vl)
        if not M:
            zero_mon.append(vl); continue
        used = set().union(*[e.free_symbols for e in M.values()]) - {W}
        groups = [g for g in groups if any(s in used for s in g)]
        for ch in itertools.product(corners(typ), repeat=len(groups)):
            sub = {s: c * n for g, cc in zip(groups, ch) for s, c in zip(g, cc)}
            Lt = {k: sp.expand(v.subs(sub)) for k, v in M.items()}
            Lt = {k: v for k, v in Lt.items() if v != 0}
            if not Lt:
                zero_corner += 1; continue
            key = canon(Lt)
            lets.setdefault(key, Lt)
            prov.setdefault(key, []).append((tuple(vl), ch))
    return lets, prov, zero_mon, zero_corner


def degree(s):
    return s[0] + s[1] + s[2]
