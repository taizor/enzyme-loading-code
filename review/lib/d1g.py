"""v2.16: the non-exit value of the four tight parts through G (notes/D1_G.md), independently of code/.

VALUE. For the parts last-247 (U), last-181 (K) (last-255, last-175 are larger by n_L + n_L rho), with W1 = W + 1, c = n_L,
Y = 2 (n_j + 1) X_{j-1}, Z' = X_{L-1} - Q3 (X_{s-1} - 1) - [T even], R = (c + 1) Z' + Y, K = 2 (c + 1)(P - 1) + c,
Delta = (c + 1) eps Q3 (T odd) or 2 (c + 1) e3 (T even), D = 1 + Y / W1, rho = D X_j / W1 and w = W1 - R:
    V = W1 - c rho - (c + 1)(D Z' + 2 (P - 1) rho) + Delta,
    V W1 = G(w) = Y^2 + Y w + (R + w)(w + Delta) - K X_j (1 + Y / (R + w))      (an identity),
and dG/dW1 = 2 W1 - R + Y + Delta + K X_j Y / W1^2, so G is increasing on W1 >= (R - Y - Delta) / 2.
Hence V >= 0 at W* + 1 if some lower bound M <= W* + 1 has 2 M - R + Y + Delta >= 0 (MONO) and G(M - R) >= 0; with M >= Y,
G(M - R) >= G2 = Y^2 + Y w + M (w + Delta) - 2 K X_j; exactly, M G(M - R) = H = M (Y^2 + Y w + M (w + Delta)) - K X_j (M + Y).

CHARTS. The layouts of the threshold lemma (lib/wlemma.Path; regions A: c = 1, B: 2 <= c <= n_x - 1, C: c = n_x + C).
A bounded group (a segment of tiers <= m, a size in [1, m], c in [2, n_x - 1]) is the region conv{V0, V1} + cone{D0, D1};
with u >= 0 and t = 1 + u its points are (V0 + u V1)/t + S D0 + T D1 (V1 itself as u -> infinity, by continuity). Every
atom q (Y, R, M, X_j, P_j, Q3, e3, c) is affine in each group, so t q(point) = q(V0 + u V1 + t(S D0 + T D1)) = q(N) + q(0) u
with N the numerators; tau = prod (1 + u_k), and every atom carries the factor tau. The tests multiply out: tau^3 G2,
tau^4 H, tau^2 MONO, with Delta~ = (c~ + tau) eps Q3~ or 2 (c~ + tau) e3~, K~ = 2 (c~ + tau)(P~ - tau) + c~ tau.
Mixtures M = (la M_a + lb M_b)/(la + lb) <= max(M_a, M_b) (la, lb >= 0, la + lb > 0) scale every other atom by la + lb.
"""
import itertools
import flint
from wlemma import Path, nonneg

RAW = ('eP', 'gP', 'eR', 'gR', 'eM', 'gM', 'eS', 'gS', 'a', 'b', 'c')
PAR = ('M', 'uP', 'SP', 'TP', 'uR', 'SR', 'TR', 'SM', 'TM', 'SS', 'TS', 'ua', 'ub', 'uc', 'B', 'C')
ALL = RAW + PAR
ctx = flint.fmpz_mpoly_ctx.get(ALL, 'lex')
g = dict(zip(ALL, ctx.gens()))
one = ctx.from_dict({(0,) * len(ALL): 1})
IX = {k: i for i, k in enumerate(ALL)}
INTEGER_VARS = ('B', 'C', 'SS', 'TS', 'SM', 'TM')      # integer parameters (sizes, free-segment offsets): branched on
REAL_VARS = ('uP', 'uR', 'ua', 'ub', 'uc', 'SP', 'TP', 'SR', 'TR')  # barycentric and cone parameters: never branched on


def orient(f, o, start_odd):
    return (f, o) if start_odd else (o, f)


def seg_num(kind, bound, start_odd, end_odd, S, T, u):
    """numerators (V0 + u V1 + t (S D0 + T D1)) of a bounded group in (odd offset e, even offset g); 'one': one tier of size
    in [1, bound]; 'cone': >= 2 tiers of size <= bound (vertices and rays of CH-REGION, notes/CHARTS.md)"""
    if kind == 'one':
        return orient(1 + u * bound, 0 * one, start_odd)
    same = (start_odd == end_odd)
    V = [(5, 2), (4 * bound + 1, 2)] if same else [(2, 1), (2 * bound, 1)]
    D = [(1, 1), (2 * bound + 1, 1)] if same else [(1, 1), (2 * bound, 1)]
    t = 1 + u
    f = V[0][0] + u * V[1][0] + t * (D[0][0] * S + D[1][0] * T)
    o = V[0][1] + u * V[1][1] + t * (D[0][1] * S + D[1][1] * T)
    return orient(f, o, start_odd)


def free_or_ones(kind, start_odd, end_odd, S, T):
    """unbounded segments (CH-START, CH-ONES): 'free1' >= 1 tier of any sizes, 'ones' >= 1 tiers of size 1 (S = v)"""
    if kind == 'empty':
        return (0 * one, 0 * one)
    if kind == 'free1':
        return orient(2 + S + T, 1 + T, start_odd) if start_odd != end_odd else orient(1 + S + T, T, start_odd)
    v = S
    fams = [(1 + v, 2 + 2 * v), (5 + 2 * v, 2 + v)] if end_odd else [(2 + 2 * v, 1 + v), (2 + v, 5 + 2 * v)]
    return fams[0 if start_odd != end_odd else 1]


def layouts(MODE, REG):
    """the layouts of verify_wlemma.charts, with bounded groups kept as homogenized parameters"""
    for hpar, jpar, spar, lpar in itertools.product((0, 1), repeat=4):
        for hpos in ('hj', 'hlt'):
            if hpos == 'hj' and hpar != jpar:
                continue
            for Pk in {'m1': ('empty',), 'm2': ('empty', 'one', 'ones'), 'm3': ('empty', 'one', 'cone')}[MODE]:
                if Pk == 'empty' and hpar != 0:
                    continue
                if Pk == 'one' and hpar != 1:
                    continue
                if hpos == 'hj' and Pk == 'empty':
                    continue
                for R2k in (('empty', 'one', 'ones' if MODE == 'm1' else 'cone') if hpos == 'hlt' else (None,)):
                    if R2k == 'empty' and jpar == hpar:
                        continue
                    if R2k == 'one' and jpar != hpar:
                        continue
                    for Mk, Sk in (('empty', 'free1'), ('free1', 'free1'), ('free1', 'empty')):
                        if Sk == 'empty' and spar != lpar:
                            continue
                        if Mk == 'empty' and spar == jpar:
                            continue
                        for case in ('H', 'S'):
                            if REG == 'B' and case == 'H' and MODE != 'm3':
                                continue
                            for eps in ((1, 0) if (lpar == 1 and spar == 0 and case == 'H') else (1,)):
                                yield dict(MODE=MODE, REG=REG, hpar=hpar, jpar=jpar, spar=spar, lpar=lpar, hpos=hpos, Pk=Pk,
                                           R2k=R2k, Mk=Mk, Sk=Sk, case=case, eps=eps)


def label(L):
    return '{MODE}{REG} {case} h{hpar}j{jpar}s{spar}l{lpar} {hpos} P={Pk} R2={R2k} M={Mk} S2={Sk} eps={eps}'.format(**L)


def build(L, mix_b=None):
    """the path, the homogenization groups, tau, the lower-bound forms {h, s, L}, the name of tier j, eps.
    mix_b: override of the lower end of n_s in case S, region B (damage tests)"""
    MODE, REG = L['MODE'], L['REG']
    m = {'m1': 1 + 0 * one, 'm2': 2 + 0 * one, 'm3': 3 + g['M']}[MODE]
    mP = m - 1
    hpar, jpar, spar, lpar, hpos, Pk, R2k, Mk, Sk, case, eps = (L[k] for k in (
        'hpar', 'jpar', 'spar', 'lpar', 'hpos', 'Pk', 'R2k', 'Mk', 'Sk', 'case', 'eps'))
    gens = list(ctx.gens())
    if Pk == 'ones':
        gens[IX['eP']], gens[IX['gP']] = free_or_ones('ones', False, (hpar - 1) % 2 == 1, g['SP'], g['TP'])
    if hpos == 'hlt' and R2k == 'ones':
        gens[IX['eR']], gens[IX['gR']] = free_or_ones('ones', hpar == 0, (jpar - 1) % 2 == 1, g['SR'], g['TR'])
    gens[IX['eM']], gens[IX['gM']] = free_or_ones(Mk, jpar == 0, (spar - 1) % 2 == 1, g['SM'], g['TM'])
    gens[IX['eS']], gens[IX['gS']] = free_or_ones(Sk, spar == 0, lpar == 1, g['SS'], g['TS'])
    if case == 'S':     # n_s > n_h = m; region B needs n_s >= 3 (c in [2, n_s - 1])
        if REG == 'B' and MODE != 'm3':
            lo = 3 if mix_b is None else mix_b
        else:
            lo = m + 1
        gens[IX['b']] = lo + g['B']
    bexpr = gens[IX['b']] if case == 'S' else g['b']
    nx = m if case == 'H' else bexpr
    if REG == 'A':
        cexpr = 1 + 0 * one
    elif REG == 'B':
        cexpr = g['c']
    else:
        cexpr = nx + g['C']
    items = []
    sub = lambda e: e.compose(*gens)
    if Pk != 'empty':
        items.append(('g', 'P', sub(g['eP']), sub(g['gP'])))
    items.append(('t', 'h', hpar, m))
    if hpos == 'hlt':
        if R2k != 'empty':
            items.append(('g', 'R2', sub(g['eR']), sub(g['gR'])))
        items.append(('t', 'j', jpar, g['a']))
    if Mk != 'empty':
        items.append(('g', 'Mid', sub(g['eM']), sub(g['gM'])))
    items.append(('t', 's', spar, bexpr))
    if Sk != 'empty':
        items.append(('g', 'S2', sub(g['eS']), sub(g['gS'])))
    P = Path(ctx, items, lpar, cexpr)
    groups = []
    tau = one
    if Pk in ('one', 'cone'):
        groups.append(([IX['eP'], IX['gP']], seg_num(Pk, mP, False, (hpar - 1) % 2 == 1, g['SP'], g['TP'], g['uP']), g['uP']))
        tau = tau * (1 + g['uP'])
    if hpos == 'hlt' and R2k in ('one', 'cone'):
        groups.append(([IX['eR'], IX['gR']], seg_num(R2k, m, hpar == 0, (jpar - 1) % 2 == 1, g['SR'], g['TR'], g['uR']), g['uR']))
        tau = tau * (1 + g['uR'])
    if hpos == 'hlt':
        groups.append(([IX['a']], (1 + g['ua'] * m,), g['ua']))
        tau = tau * (1 + g['ua'])
    if case == 'H':
        groups.append(([IX['b']], (1 + g['ub'] * m,), g['ub']))
        tau = tau * (1 + g['ub'])
    if REG == 'B':
        groups.append(([IX['c']], (2 + g['uc'] * (nx - 1),), g['uc']))
        tau = tau * (1 + g['uc'])
    jn = 'j' if hpos == 'hlt' else 'h'
    ts = P.t['s']
    forms = {'h': P.beta('h'), 's': P.beta('s')}
    if lpar:
        forms['L'] = P.last()
    else:   # beta_main >= c X_{L-1} + c - 1 + (2 Pi_s - X_{s-1} | 2 Pi_s (n_s + 1) - X_s)  (LASTEVEN, verify_wlemma)
        forms['L'] = P.c * P.XL + P.c - 1 + ((2 * ts['Pi'] - ts['Xm1']) if Sk == 'empty' else (2 * ts['Pi'] * (ts['n'] + 1) - ts['X']))
    return P, groups, tau, forms, jn, eps


def raw_atoms(P, M, jn):
    tj, ts = P.t[jn], P.t['s']
    Q3 = P.after('s')
    return {'Y': 2 * (tj['n'] + 1) * tj['Xm1'], 'R': P.R(j=jn, s='s'), 'M': M, 'Xj': tj['X'], 'Pj': P.after(jn),
            'Q3': Q3, 'e3': P.XL - Q3 * ts['X'], 'c': P.c}


def homog_atom(q, groups):
    """tau q(point) for an atom affine in each group: per group q <- q(N) + q(0) u"""
    for idx, nums, u in groups:
        gens = list(ctx.gens())
        zero = list(ctx.gens())
        for i, nv in zip(idx, nums):
            gens[i] = nv
            zero[i] = 0 * nv
        q = q.compose(*gens) + q.compose(*zero) * u
    return q


def group_affine(q, groups):
    """the atom has total degree <= 1 in the raw variables of every group"""
    for idx, _, _ in groups:
        if max((sum(mo[i] for i in idx) for mo in q.monoms()), default=0) > 1:
            return False
    return True


def atoms_of(P, M, groups, jn):
    return {k: homog_atom(v, groups) for k, v in raw_atoms(P, M, jn).items()}


def positive_const(p):
    """p has nonnegative coefficients and a positive constant term (so p > 0 on the orthant)"""
    if p.is_zero() or not nonneg(p):
        return False
    z = p.compose(*([0 * one] * len(ALL)))
    return (not z.is_zero()) and int(z.coeffs()[0]) > 0


def tests(A, tau, lodd, eps, lam=None, use_H=True, damage=None):
    """'G2' or 'H' if the scaled test has nonnegative coefficients (with MONO), else None.
    lam = (Ma, Mb, la, lb): M = (la Ma + lb Mb)/(la + lb), every other atom times la + lb"""
    if lam is None:
        M, S = A['M'], 1 + 0 * tau
    else:
        Ma, Mb, la, lb = lam
        M, S = la * Ma + lb * Mb, la + lb
    Y, R, Xj, Pj, Q3, e3, c = (A[k] * S for k in ('Y', 'R', 'Xj', 'Pj', 'Q3', 'e3', 'c'))
    T = tau * S
    w = M - R
    Dl = (c + T) * eps * Q3 if lodd else 2 * (c + T) * e3
    K = 2 * (c + T) * (Pj - T) + c * T
    if damage == 'noK':
        K = 0 * K
    if damage == 'tau':
        T = 1 + 0 * T
    mono = T * (2 * M - R + Y) + Dl
    if damage == 'nomono':
        mono = 0 * mono
    if not nonneg(mono):
        return None
    G2 = T * Y * Y + T * Y * w + T * M * w + M * Dl - 2 * K * Xj
    if (nonneg(M - Y) or damage == 'noMY') and nonneg(G2):
        return 'G2'
    if not use_H:
        return None
    Hx = T * (M * Y * Y + M * Y * w + M * M * w) + M * M * Dl - K * Xj * (M + Y)
    if nonneg(Hx):
        return 'H'
    return None


WEIGHTS = ((1, 1), (1, 2), (2, 1), (1, 4), (4, 1), (1, 8), (8, 1))


def leaf(As, tau, lodd, eps, order, use_H=True, slopes=True, damage=None):
    for k in order:
        r = tests(As[k], tau, lodd, eps, use_H=use_H, damage=damage)
        if r:
            return f'{r}:{k}'
    for a_, b_ in (('h', 'L'), ('s', 'L'), ('h', 's')):
        if a_ not in As or b_ not in As:
            continue
        for la, lb in WEIGHTS:
            r = tests(As[a_], tau, lodd, eps, lam=(As[a_]['M'], As[b_]['M'], la + 0 * tau, lb + 0 * tau), use_H=use_H, damage=damage)
            if r:
                return f'{r}:{a_}{la}+{b_}{lb}'
        if not slopes:
            continue
        fa = As[a_]['M'] - As[a_]['R']
        fb = As[b_]['M'] - As[b_]['R']
        Ka, Kb = fa.derivative('C'), fb.derivative('C')
        if nonneg(-Ka) and nonneg(Kb) and positive_const(Kb - Ka):
            r = tests(As[a_], tau, lodd, eps, lam=(As[a_]['M'], As[b_]['M'], Kb, -Ka), use_H=use_H, damage=damage)
            if r:
                return f'{r}:{a_}+{b_} slopes'
    return None


def subst(As, tau, var, shift):
    if shift is None:
        return {k: {a: v.subs({var: 0}) for a, v in A.items()} for k, A in As.items()}, tau.subs({var: 0})
    gens = list(ctx.gens())
    gens[IX[var]] = g[var] + shift
    return {k: {a: v.compose(*gens) for a, v in A.items()} for k, A in As.items()}, tau.compose(*gens)


def bb(As, tau, lodd, eps, order, depth, maxdepth, path, leaves, **kw):
    """branch-and-bound on the integer parameters only (var = 0 | var -> var + 1)"""
    r = leaf(As, tau, lodd, eps, order, **kw)
    if r:
        leaves.append(('/'.join(path) or '-', r))
        return True
    if depth >= maxdepth:
        return False
    for var in INTEGER_VARS:
        if any(v.degrees()[IX[var]] > 0 for A in As.values() for v in A.values()):
            break
    else:
        return False
    A0, t0 = subst(As, tau, var, None)
    A1, t1 = subst(As, tau, var, 1)
    return bb(A0, t0, lodd, eps, order, depth + 1, maxdepth, path + [var + '=0'], leaves, **kw) and \
        bb(A1, t1, lodd, eps, order, depth + 1, maxdepth, path + [var + '>=1'], leaves, **kw)


MODE_OPTS = {'m1': dict(use_H=True, slopes=True, maxdepth=10), 'm2': dict(use_H=True, slopes=True, maxdepth=10),
             'm3': dict(use_H=False, slopes=False, maxdepth=6)}


def certify_layout(L, damage=None, mix_b=None, opts=None):
    """(True, leaves) if every leaf of the layout passes; forms tried: x (h or s) first, then the others"""
    P, groups, tau, forms, jn, eps = build(L, mix_b=mix_b)
    o = dict(MODE_OPTS[L['MODE']])
    if opts:
        o.update(opts)
    maxdepth = o.pop('maxdepth')
    x = 'h' if L['case'] == 'H' else 's'
    order = [x] + [k for k in ('h', 's', 'L') if k != x]
    As = {k: atoms_of(P, forms[k], groups, jn) for k in forms}
    leaves = []
    ok = bb(As, tau, P.lodd, eps, order, 0, maxdepth, [], leaves, damage=damage, **o)
    return ok, leaves
