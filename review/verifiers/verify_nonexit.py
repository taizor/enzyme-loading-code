"""v2.16: the non-exit letters of kind (d) in Proposition S134 (row C157_d1), independently of code/ (notes/D1_G.md).

    python3 review/verifiers/verify_nonexit.py [--resume]

Statement. For every (path, j, s) of every length (1 <= j <= L - 3, j < s <= L - 1), every non-exit (column, block) part of
the 16 last generator columns has value >= 0 at W + 1 = W* + 1, in the kind (d) model of verify_exit.py.

VALUE     (identities) V W1 = G(W1 - R); dG/dW1 = 2 W1 - R + Y + Delta + K X_j Y / W1^2; M G(M - R) = H; G - G2 = K X_j (M - Y)/M.
COVERAGE  the 1,989 homogenized layouts = an independent constraint list of the threshold-lemma charts; per layout the
          threshold comparisons (n_s > n_h in case S, n_s in [1, n_h] in case H, region A/B/C ranges of n_L, P < n_h, R2, n_j <= n_h).
COVER     every (path, j, s) of every length lies in one of the 24 exit configurations (37 shape classes); J1 = S0 = S1 = 0.
CHARTS    bounded groups = the two vertex charts of lib/wlemma.seg_regions (u^0, u^1 coefficients); unbounded groups identical;
          at random rational barycentric points: homogenized atoms = tau q, scaled tests = tau^k (MONO, M - Y, G2, H).
REGIONS   m1, m2 (then m3): every layout closed by MONO and G2 (M >= Y) or H at a form or a mixture, after a branch-and-bound
          on integer parameters only (STRUCTURE: checked first); every leaf re-checked with the formulas of this file (H leaves: M > 0);
          the leaves form a complete tree.
VALUE-MODEL, SIX  per configuration: the model value of the four tight parts = W1^2 V (+ W1^2 c + c rho W1^2 for 255, 175);
          the six other parts have nonnegative coefficients on a rule-form domain.
REGRESS   (before REGIONS) explicit paths: G >= 0 and MONO at max(beta_h, beta_s, beta_last); chart atoms and forms = definitions.
Checkpoints review/out/nonexit_ckpt_<mode>.jsonl (--resume). Writes review/out/ledger_nonexit.json.
"""
import itertools, json, os, random, sys, time
from fractions import Fraction
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
from exact import check
import sympy as sp

t00 = time.time()
led = []
OUT = os.path.join(R_, 'out')
os.makedirs(OUT, exist_ok=True)
RESUME = '--resume' in sys.argv
TIGHT = {'last-247': ('U', 0), 'last-181': ('K', 0), 'last-255': ('U', 1), 'last-175': ('K', 1)}
SIXP = ('last-246', 'last-250', 'last-168', 'last-174', 'last-251', 'last-183')


# ---------------------------------------------------------------- VALUE (abstract identities)
def value_identities():
    W1, Y, c, Zp, P, Xj, Dl, M = sp.symbols('W1 Y c Zp P Xj Dl M', positive=True)
    D = 1 + Y / W1
    rho = D * Xj / W1
    V = W1 - c * rho - (c + 1) * (D * Zp + 2 * (P - 1) * rho) + Dl
    R = (c + 1) * Zp + Y
    K = 2 * (c + 1) * (P - 1) + c
    Gf = lambda w: Y ** 2 + Y * w + (R + w) * (w + Dl) - K * Xj * (1 + Y / (R + w))
    check(sp.simplify(V * W1 - Gf(W1 - R)) == 0, 'VALUE: V W1 = G(W1 - R)')
    check(sp.simplify(sp.diff(Gf(W1 - R), W1) - (2 * W1 - R + Y + Dl + K * Xj * Y / W1 ** 2)) == 0, 'VALUE: dG/dW1')
    H = M * (Y ** 2 + Y * (M - R) + M * (M - R + Dl)) - K * Xj * (M + Y)
    check(sp.simplify(M * Gf(M - R) - H) == 0, 'VALUE: M G(M - R) = H')
    G2 = Y ** 2 + Y * (M - R) + M * (M - R + Dl) - 2 * K * Xj
    check(sp.simplify(Gf(M - R) - G2 - K * Xj * (M - Y) / M) == 0, 'VALUE: G - G2 = K X_j (M - Y)/M')


if __name__ == '__main__':
    value_identities()
    print(f'VALUE identities ({time.time() - t00:.0f}s)', flush=True)

import exitd as X


def exit_configs():
    out = []
    for cf in X.configs():
        if not X.feasible(cf) or cf['J1']:
            continue
        subs = [cf]
        if cf['PARAM'] == 'II' and not cf['lodd']:
            subs = [dict(cf, s2='ne0'), dict(cf, s2='ne1')] + ([dict(cf, s2='empty')] if not cf['sodd'] else [])
        for c2 in subs:
            if c2['lodd'] and not c2['sodd']:
                out += [dict(c2, bmin=2, eps=1), dict(c2, eps=0)]
            else:
                out.append(dict(c2, eps=1))
    return out


def part_value(cf, q, W1, cv, blk):
    """W1^2 times the value of the (column, block) part in the kind (d) model (as in verify_exit.py) and the domain test"""
    import core_d as K
    Wf = W1 - 1
    c = q['c']
    DW = W1 + 2 * (q['a'] + 1) * q['Xjm1']
    rW = DW * q['Xj']
    kap = 2 * (q['P'] - 1) * rW
    XL = q['XL']
    if cf['lodd']:
        An, Bn = DW * W1 * XL + kap, DW * W1 * (XL - 1) + kap
    else:
        An, Bn = DW * W1 * (XL - 1) + kap, DW * W1 * XL + kap
    sh = DW * W1 * (q['Xsm1'] - 1) * q['Q2']
    extra = cf['eps'] * W1 * W1 * q['Q2'] if cf['lodd'] else 2 * q['e2'] * W1 * W1
    col = [X.ev(e, c, Wf) for e in cv]
    ix = (0, 1, 2) if blk == 'U' else (4, 3, 5)
    lead, oth, x2 = (col[i] for i in ix)
    Nn, Ww = sp.symbols('Nn Ww', nonnegative=True)
    def posnw(e):
        e = sp.expand(sp.sympify(e).subs({K.n: 1 + Nn, K.W: 1 + Nn + Ww}))
        return e == 0 or all(co >= 0 for co in sp.Poly(e, Nn, Ww).coeffs())
    so = -1 if posnw(cv[ix[1]]) else 1
    lo_end, hi_end = (-An, Bn) if blk == 'U' else (-Bn, An)
    if posnw(cv[ix[2]]):
        end = lo_end + sh + (extra if blk == 'U' else 0)
    else:
        end = hi_end - sh - (extra if blk == 'K' else 0)
    return W1 * W1 * lead + so * rW * oth + x2 * end, dict(DW=DW, rW=rW)


def run_cf(cf):
    q = X.quantities(cf)
    doms = X.all_domains(cf, q)
    cols = dict(X.columns())
    c = q['c']
    # VALUE model identity on a generic W1 (beta_s + w)
    W1 = doms['beta_s'] + X.G['w']
    Zp = q['XL'] - q['Q2'] * (q['Xsm1'] - 1) - (0 if cf['lodd'] else 1)
    Dl = (c + 1) * cf['eps'] * q['Q2'] if cf['lodd'] else 2 * (c + 1) * q['e2']
    nid = 0
    for part, (blk, big) in TIGHT.items():
        p, aux = part_value(cf, q, W1, cols[part], blk)
        V = W1 ** 3 - c * aux['rW'] - (c + 1) * (aux['DW'] * W1 * Zp + 2 * (q['P'] - 1) * aux['rW']) + Dl * W1 * W1
        diff = p - V - (c * W1 * W1 + c * aux['rW'] if big else 0)
        if not diff.is_zero():
            return X.label(cf), 'VALUE-MODEL ' + part, None
        nid += 1
    # SIX: some domain with nonnegative coefficients
    used = {}
    for part in SIXP:
        for blk in ('U', 'K'):
            cv = cols[part]
            xb = cv[0:3] if blk == 'U' else cv[3:6]
            if all(e == 0 for e in xb):
                continue
            hit = None
            for dn in ('beta_s', 'blast', 'bmain', 'beta_j', 'beta_j1', 'beta_0'):
                if dn not in doms:
                    continue
                p, _ = part_value(cf, q, doms[dn] + X.G['w'], cv, blk)
                if X.nonneg(p):
                    hit = dn
                    break
            if hit is None:
                return X.label(cf), f'SIX {part}:{blk}', None
            used[f'{part}:{blk}'] = hit
    return X.label(cf), None, dict(nid=nid, used=used)


# ---------------------------------------------------------------- independent leaf re-check (verifier-side formulas)
def vpolys(A, tau, lodd, eps, lam=None, want=('MONO', 'MY', 'G2', 'H')):
    """tt^2 MONO, tt (M - Y), tt^3 G2, tt^4 H from homogenized atoms (tt = tau (la + lb)), written here independently of
    lib/d1g.tests: every atom carries tt, Delta and K carry tt^2"""
    if lam is None:
        Mt, Sc = A['M'], 1 + 0 * tau
    else:
        Mt, Sc = lam[2] * lam[0] + lam[3] * lam[1], lam[2] + lam[3]
    Yt, Rt, Xt, Pt, Qt, et, ct = (A[k] * Sc for k in ('Y', 'R', 'Xj', 'Pj', 'Q3', 'e3', 'c'))
    tt = tau * Sc
    Dt = (ct + tt) * eps * Qt if lodd else 2 * (ct + tt) * et
    Kt = 2 * (ct + tt) * (Pt - tt) + ct * tt
    wt = Mt - Rt
    out = {}
    if 'M' in want:
        out['M'] = Mt
    if 'MONO' in want:
        out['MONO'] = tt * (2 * Mt - Rt + Yt) + Dt
    if 'MY' in want:
        out['MY'] = Mt - Yt
    if 'G2' in want:
        out['G2'] = tt * Yt * Yt + tt * Yt * wt + tt * Mt * wt + Mt * Dt - 2 * Kt * Xt
    if 'H' in want:
        out['H'] = tt * Mt * (Yt * Yt + Yt * wt + Mt * wt) + Mt * Mt * Dt - Kt * Xt * (Mt + Yt)
    return out


def vtests(A, tau, lodd, eps, kind, lam=None):
    from d1g import nonneg
    if kind not in ('G2', 'H'):
        return False
    q = vpolys(A, tau, lodd, eps, lam, want=('MONO', 'MY', 'G2') if kind == 'G2' else ('MONO', 'H', 'M'))
    if not nonneg(q['MONO']):
        return False
    if kind == 'G2':
        return nonneg(q['MY']) and nonneg(q['G2'])
    # H = M G(M - R): G >= 0 needs M > 0 (nonnegative coefficients and a positive constant term)
    z = q['M'].compose(*([0 * q['M']] * q['M'].context().nvars()))
    return nonneg(q['M']) and not z.is_zero() and int(z.coeffs()[0]) > 0 and nonneg(q['H'])


def recheck(L, leaves):
    """every leaf: apply the path, then the claimed test with the verifier's formulas; the leaves must cover the
    branch tree (each split var = 0 / var >= 1 has both children)"""
    import d1g
    P, groups, tau, forms, jn, eps = d1g.build(L)
    base = {k: d1g.atoms_of(P, forms[k], groups, jn) for k in forms}
    paths = []
    for path, how in leaves:
        As, tt = base, tau
        steps = [] if path == '-' else path.split('/')
        for st in steps:
            var, op = (st[:-2], '=0') if st.endswith('=0') and not st.endswith('>=0') else (st[:-3], '>=1')
            if var not in d1g.INTEGER_VARS:
                return f'branch on a non-integer parameter {var}'
            As, tt = d1g.subst(As, tt, var, None if op == '=0' else 1)
        kind, rest = how.split(':')
        if '+' not in rest:
            ok = vtests(As[rest], tt, P.lodd, eps, kind)
        elif rest.endswith(' slopes'):
            a_, b_ = rest[:-7].split('+')
            fa, fb = As[a_]['M'] - As[a_]['R'], As[b_]['M'] - As[b_]['R']
            Ka, Kb = fa.derivative('C'), fb.derivative('C')
            ok = d1g.nonneg(-Ka) and d1g.nonneg(Kb) and d1g.positive_const(Kb - Ka) and \
                vtests(As[a_], tt, P.lodd, eps, kind, lam=(As[a_]['M'], As[b_]['M'], Kb, -Ka))
        else:
            pa, pb = rest.split('+')
            a_, la, b_, lb = pa[0], int(pa[1:]), pb[0], int(pb[1:])
            ok = la > 0 and lb > 0 and vtests(As[a_], tt, P.lodd, eps, kind, lam=(As[a_]['M'], As[b_]['M'], la + 0 * tt, lb + 0 * tt))
        if not ok:
            return f'leaf {path} {how}'
        paths.append(steps)
    # coverage of the branch tree: a set of paths is complete iff it is ['-'] or splits on one var into two complete sets
    def complete(ps):
        if [] in ps:
            return len(ps) == 1
        var = ps[0][0][:-2] if ps[0][0].endswith('=0') else ps[0][0][:-3]
        z = [p[1:] for p in ps if p[0] == var + '=0']
        o = [p[1:] for p in ps if p[0] == var + '>=1']
        return len(z) + len(o) == len(ps) and z and o and complete(z) and complete(o)
    if not complete(paths):
        return 'branch tree incomplete'
    return None


def run_layout(L):
    from d1g import build, raw_atoms, group_affine, certify_layout, label
    t = time.time()
    P, groups, tau, forms, jn, eps = build(L)
    for k, Mf in forms.items():
        for a, v in raw_atoms(P, Mf, jn).items():
            if not group_affine(v, groups):
                return label(L), f'AFFINE {k}:{a}', [], 0
    ok, leaves = certify_layout(L)
    if not ok:
        return label(L), 'REGION', leaves, 0
    err = recheck(L, leaves)
    return label(L), err, leaves, round(time.time() - t, 1)


def expected_skeletons(mode, reg):
    """the layouts of the threshold-lemma charts, written out as constraints (independently of d1g.layouts):
    h first largest of 0..j with n_h = m; P (tiers 0..h-1, < m): empty forces h = 0 (even), one tier h = 1 (n_h = 1: h = 0);
    R2 (h+1..j-1) only when h < j: empty iff j = h + 1, one tier iff j = h + 2; middle j+1..s-1 and S2 = s+1..L-1 by the
    parities (empty iff adjacent); case H (n_s <= n_h) and S (n_s > n_h); region B empty unless n_x >= 3; eps in {1, 0}
    exactly for T odd, s even, case H"""
    out = set()
    kinds = {'m1': ('empty',), 'm2': ('empty', 'one', 'ones'), 'm3': ('empty', 'one', 'cone')}[mode]
    for hpar, jpar, spar, lpar in itertools.product((0, 1), repeat=4):
        for hpos in ('hj', 'hlt'):
            for Pk in kinds:
                for R2k in ((None,) if hpos == 'hj' else ('empty', 'one', 'ones' if mode == 'm1' else 'cone')):
                    for Mk in ('empty', 'free1'):
                        for Sk in ('empty', 'free1'):
                            for case in ('H', 'S'):
                                for eps in (0, 1):
                                    if hpos == 'hj' and hpar != jpar:
                                        continue
                                    if Pk == 'empty' and hpar != 0 or Pk == 'one' and hpar != 1:
                                        continue
                                    if hpos == 'hj' and Pk == 'empty':
                                        continue      # h = j = 0 needs j >= 1
                                    if R2k == 'empty' and jpar == hpar or R2k == 'one' and jpar != hpar:
                                        continue
                                    if Mk == 'empty' and Sk == 'empty':
                                        continue      # at least one of s - j >= 2, L - 1 - s >= 1 (j <= L - 3)
                                    if Mk == 'empty' and spar == jpar or Sk == 'empty' and spar != lpar:
                                        continue
                                    if reg == 'B' and case == 'H' and mode != 'm3':
                                        continue
                                    if eps == 0 and not (lpar == 1 and spar == 0 and case == 'H'):
                                        continue
                                    out.add((hpar, jpar, spar, lpar, hpos, Pk, R2k, Mk, Sk, case, eps))
    return out


def evq(p, vals):
    tot = Fraction(0)
    for mo, co in zip(p.monoms(), p.coeffs()):
        term = Fraction(int(co))
        for i, k in enumerate(mo):
            if k:
                term *= vals[i] ** int(k)
        tot += term
    return tot


def regions(mode, Pool):
    from d1g import layouts, label
    ck = os.path.join(OUT, f'nonexit_ckpt_{mode}.jsonl')
    done = {}
    if RESUME and os.path.exists(ck):
        for line in open(ck):
            r = json.loads(line)
            done[r['label']] = r
    elif os.path.exists(ck):
        os.remove(ck)
    Ls = [L for reg in ('A', 'B', 'C') for L in layouts(mode, reg)]
    labs = [label(L) for L in Ls]
    check(len(set(labs)) == len(labs), f'REGIONS: unique layout labels {mode}')
    todo = [L for L in Ls if label(L) not in done]
    with Pool(2, maxtasksperchild=10) as pool, open(ck, 'a') as fh:
        for lab, err, leaves, sec in pool.imap_unordered(run_layout, todo, chunksize=1):
            check(err is None, f'REGIONS: {err} {lab}')
            r = dict(label=lab, leaves=leaves, sec=sec)
            fh.write(json.dumps(r) + '\n')
            fh.flush()
            done[lab] = r
    nl, st = 0, {}
    for lab in labs:
        r = done[lab]
        check(len(r['leaves']) >= 1, f'REGIONS: leaves {lab}')
        nl += len(r['leaves'])
        for _, how in r['leaves']:
            k = how.split(':')[0] + (' slope-mix' if 'slopes' in how else (' mix' if '+' in how else ''))
            st[k] = st.get(k, 0) + 1
    print(f'REGIONS {mode}: {len(labs)} layouts, {nl} leaves {st} ({time.time() - t00:.0f}s)', flush=True)
    return len(labs), nl, st


if __name__ == '__main__':
    import multiprocessing
    Pool = multiprocessing.get_context('fork').Pool
    SpawnPool = multiprocessing.get_context('spawn').Pool   # m3: fresh workers (memory), recycled every 10 layouts
    import d1g
    from d1g import g, one, seg_num, free_or_ones, layouts, label, build, raw_atoms
    from wlemma import seg_regions

    # ------------------------------------------------------------ STRUCTURE: the search splits integer parameters only
    # (n_s offset B, n_L offset C, free-segment offsets SS, TS, SM, TM); barycentric u and cone S, T of bounded groups are real
    check(set(d1g.INTEGER_VARS) <= {'B', 'C', 'SS', 'TS', 'SM', 'TM'}, 'STRUCTURE: branch variables are integer parameters')
    # ------------------------------------------------------------ COVERAGE and the threshold comparisons
    ncov = 0
    for mode in ('m1', 'm2', 'm3'):
        for reg in ('A', 'B', 'C'):
            got = [tuple(L[k] for k in ('hpar', 'jpar', 'spar', 'lpar', 'hpos', 'Pk', 'R2k', 'Mk', 'Sk', 'case', 'eps'))
                   for L in layouts(mode, reg)]
            check(len(got) == len(set(got)) and set(got) == expected_skeletons(mode, reg), f'COVERAGE: layouts {mode} {reg}')
            for L in layouts(mode, reg):
                P, groups, tau, forms, jn, eps = build(L)
                m = {'m1': 1 + 0 * one, 'm2': 2 + 0 * one, 'm3': 3 + g['M']}[mode]
                gr = {str(u): (idx, nums) for idx, nums, u in groups}
                ns = P.t['s']['n']
                if L['case'] == 'S':            # n_s > n_h; region B needs n_s >= 3
                    lo = 3 if (reg == 'B' and mode != 'm3') else m + 1
                    check(ns == lo + g['B'] and 'ub' not in gr, f'THRESHOLD: n_s range {label(L)}')
                    nx = ns
                else:                           # n_s <= n_h = n_x
                    check(ns == g['b'] and gr['ub'][1] == (1 + g['ub'] * m,), f'THRESHOLD: n_s in [1, n_h] {label(L)}')
                    nx = m
                if reg == 'A':
                    check(P.c == 1 + 0 * one and 'uc' not in gr, f'THRESHOLD: region A {label(L)}')
                elif reg == 'B':
                    check(P.c == g['c'] and gr['uc'][1] == (2 + g['uc'] * (nx - 1),), f'THRESHOLD: region B {label(L)}')
                else:
                    check(P.c == nx + g['C'] and 'uc' not in gr, f'THRESHOLD: region C {label(L)}')
                ts_ = P.t['s']             # the lower bounds M: rule forms at h and s, the last form (beta_main bound for even T)
                lf = P.last() if L['lpar'] else P.c * P.XL + P.c - 1 + ((2 * ts_['Pi'] - ts_['Xm1']) if L['Sk'] == 'empty'
                                                                       else (2 * ts_['Pi'] * (ts_['n'] + 1) - ts_['X']))
                check(forms == {'h': P.beta('h'), 's': P.beta('s'), 'L': lf}, f'THRESHOLD: lower-bound forms {label(L)}')
                if L['hpos'] == 'hlt':
                    check(gr['ua'][1] == (1 + g['ua'] * m,), f'THRESHOLD: n_j in [1, n_h] {label(L)}')
                    if L['R2k'] in ('one', 'cone'):
                        check(gr['uR'][1] == seg_num(L['R2k'], m, L['hpar'] == 0, (L['jpar'] - 1) % 2 == 1, g['SR'], g['TR'], g['uR']),
                              f'THRESHOLD: R2 tiers <= n_h {label(L)}')
                if L['Pk'] in ('one', 'cone'):
                    check(gr['uP'][1] == seg_num(L['Pk'], m - 1, False, (L['hpar'] - 1) % 2 == 1, g['SP'], g['TP'], g['uP']),
                          f'THRESHOLD: P tiers < n_h {label(L)}')
                ncov += 1
    led.append(dict(id='NX-COVERAGE', status='ANALYTIC_PROOF', what=f'{ncov} layouts = the constraint list of the threshold-lemma '
                    'charts (h first largest, P < n_h, R2 and n_j <= n_h, regions A, B, C by n_x)'))
    print(f'COVERAGE: {ncov} layouts ({time.time() - t00:.0f}s)', flush=True)

    # ------------------------------------------------------------ COVER: every (path, j, s) of every length, by shape class
    # A (path, j, s) with 1 <= j <= L - 3, j < s <= L - 1 has: the parities of j, s, L - 1; s - j = 1 or >= 2; S2 = tiers
    # s+1..L-1 of length 0, 1 or >= 2 (length 0 forces s - j >= 2, since j <= L - 3); for T even and S2 nonempty
    # e2 <= Q2 - 2 or e2 = Q2 - 1 (0 <= e2 <= Q2 - 1, segment lemma); for T odd and s even n_s = 1 or >= 2.
    # Each class must lie in a configuration of exit_configs() whose parametrization covers it.
    cfs = exit_configs()
    hit = set()
    ncls = 0
    for jo, so, lo, gap, s2len, e2c, nsc in itertools.product((0, 1), (0, 1), (0, 1), ('1', '2+'), (0, 1, 2), ('le', 'eq'), ('1', '2+')):
        if gap == '1' and so == jo or s2len == 0 and (gap == '1' or lo != so) or s2len == 1 and lo == so:
            continue                                  # parity of adjacent tiers; s = L - 1 has the parity of L - 1
        if e2c == 'eq' and (lo or s2len == 0):
            continue                                  # the e2 split is used only for T even, S2 nonempty
        if nsc == '1' and not (lo and not so):
            continue                                  # the n_s split only for T odd, s even
        want = dict(PARAM='I' if gap == '1' else 'II', jodd=jo, sodd=so, lodd=lo)
        if gap == '1':
            want['s2'] = 'one' if s2len == 1 else 'multi'
        elif not lo:
            want['s2'] = 'empty' if s2len == 0 else ('ne1' if e2c == 'eq' else 'ne0')
        if lo and not so:
            want.update(dict(eps=0) if nsc == '1' else dict(eps=1, bmin=2))
        else:
            want['eps'] = 1
        m_ = [k for k, cf in enumerate(cfs) if all(cf.get(a) == b for a, b in want.items())]
        check(len(m_) >= 1, f'COVER: no configuration for {want} gap {gap} S2 length {s2len}')
        hit.update(m_)
        ncls += 1
    check(hit == set(range(len(cfs))), 'COVER: every configuration is used')
    # J1 configurations are the specializations S0 = S1 = 0 of the others
    for cf in X.configs():
        if not cf['J1'] or not X.feasible(cf):
            continue
        cf0 = dict(cf, J1=False)
        q1, q0 = X.quantities(cf1 := dict(cf, s2=cf.get('s2', 'any'))), X.quantities(dict(cf0, s2=cf0.get('s2', 'any')))
        gens = list(X.CTX.gens())
        gens[X.NAMES.index('S0')] = 0 * gens[0]
        gens[X.NAMES.index('S1')] = 0 * gens[0]
        for k in ('Xjm1', 'Xj', 'Xsm1', 'XL', 'P', 'Q2', 'e2', 'beta_s', 'blast'):
            check(q1[k] == q0[k].compose(*gens), f'COVER: J1 = S0 = S1 = 0 ({k})')
    led.append(dict(id='NX-COVER', status='ANALYTIC_PROOF', what=f'{ncls} shape classes of (path, j, s) (parities, s - j, S2 length, '
                    'e2 and n_s splits) of every length, each inside one of the 24 configurations; J1 = specialization'))
    print(f'COVER: {ncls} shape classes ({time.time() - t00:.0f}s)', flush=True)

    # ------------------------------------------------------------ CHARTS: groups against lib/wlemma.seg_regions
    nch = 0
    for mv in (1 + 0 * one, 2 + 0 * one, 3 + g['M']):
        for so, eo in itertools.product((False, True), repeat=2):
            for kind in ('one', 'cone'):
                e_, g_ = seg_num(kind, mv, so, eo, g['SP'], g['TP'], g['uP'])
                ref = seg_regions(mv, so, eo, kind, g['SP'], g['TP'])
                # N(u) = V0 + u V1 + (1 + u)(S D0 + T D1): linear in u, u^0 and u^1 coefficients = the two vertex charts
                check(e_.degrees()[d1g.IX['uP']] <= 1 and g_.degrees()[d1g.IX['uP']] <= 1, 'CHARTS: linear in u')
                v0 = (e_.subs({'uP': 0}), g_.subs({'uP': 0}))
                v1 = (e_.derivative('uP'), g_.derivative('uP'))
                check(len(ref) == 2 and v0 == (ref[0][1], ref[0][2]) and v1 == (ref[1][1], ref[1][2]), f'CHARTS: {kind} m={mv} {so} {eo}')
                nch += 1
            for kind in ('free1', 'ones'):
                ref = seg_regions(mv, so, eo, kind, g['SM'], g['TM'])
                check(len(ref) == 1 and (ref[0][1], ref[0][2]) == free_or_ones(kind, so, eo, g['SM'], g['TM']), f'CHARTS: {kind} {so} {eo}')
                nch += 1
    # homogenization and the scaled tests against direct evaluation (exact rationals)
    rnd = random.Random(1606)
    nh = 0
    for mode in ('m1', 'm2', 'm3'):
        for reg in ('A', 'B', 'C'):
            Ls = list(layouts(mode, reg))
            for L in rnd.sample(Ls, min(5, len(Ls))):
                P, groups, tau, forms, jn, eps = build(L)
                for fk in ('h', 's', 'L'):
                    raw = raw_atoms(P, forms[fk], jn)
                    hom = {k: d1g.homog_atom(v, groups) for k, v in raw.items()}
                    for trial in range(2):
                        vals = [Fraction(rnd.randint(0, 6), rnd.randint(1, 3)) for _ in d1g.ALL]
                        for i in range(len(d1g.RAW)):
                            vals[i] = Fraction(0)
                        for idx, nums, u in groups:       # the barycentric point of each group
                            uv = evq(u, vals)
                            for i, nv in zip(idx, nums):
                                vals[i] = evq(nv, vals) / (1 + uv)
                        tv = evq(tau, vals)
                        d = {k: evq(raw[k], vals) for k in raw}
                        hv = {k: evq(hom[k], vals) for k in raw}
                        for k in raw:
                            check(hv[k] == tv * d[k], f'CHARTS: homogenization {k}')
                        tp = vpolys(hv, tv, P.lodd, eps)       # the scaled-test formulas on the evaluated atoms
                        c_ = d['c']
                        Dl = (c_ + 1) * eps * d['Q3'] if P.lodd else 2 * (c_ + 1) * d['e3']
                        Kk = 2 * (c_ + 1) * (d['Pj'] - 1) + c_
                        M, Y, R, Xj = d['M'], d['Y'], d['R'], d['Xj']
                        w = M - R
                        direct = dict(MONO=(2 * M - R + Y + Dl, 2), MY=(M - Y, 1),
                                      G2=(Y * Y + Y * w + M * (w + Dl) - 2 * Kk * Xj, 3),
                                      H=(M * (Y * Y + Y * w + M * (w + Dl)) - Kk * Xj * (M + Y), 4))
                        for k, (dv, pw) in direct.items():
                            check(tp[k] == tv ** pw * dv, f'CHARTS: scaled test {k}')
                        nh += 1
    led.append(dict(id='NX-CHARTS', status='ANALYTIC_PROOF', what=f'bounded groups = vertex charts of lib/wlemma.seg_regions ({nch} '
                    'cases; conv{V0, V1} + cone, V1 as u -> infinity); unbounded groups identical; homogenized atoms = tau times '
                    f'the atom and the scaled tests = tau^k times MONO, M - Y, G2, H at the barycentric point ({nh} exact checks)'))
    print(f'CHARTS: {nch} group charts, {nh} exact point checks ({time.time() - t00:.0f}s)', flush=True)

    # ------------------------------------------------------------ REGRESS: explicit paths
    import domains
    import flint
    from wlemma import Path
    ctx1 = flint.fmpz_mpoly_ctx.get(('z',), 'lex'); z1 = ctx1.gens()[0]
    rnd = random.Random(1616)
    nreg = 0
    natoms = 0
    minrel = None
    for trial in range(1500):
        T_ = rnd.randint(5, 10)
        ns = [rnd.choice([1, 1, 1, 2, 2, 3, 5]) for _ in range(T_)]
        L_ = T_ - 1
        c = ns[L_]
        rl = domains.rule(ns)
        Xc = [ns[0] + 1]
        for t in range(1, L_):
            Xc.append((ns[t] + 1) * Xc[-1] + (ns[t] if t % 2 else 0))
        PiL = domains.pr(ns, 0, L_ - 1)
        E0 = sum(ns[k] * domains.pr(ns, k + 1, L_ - 2) for k in range(0, L_ - 1) if k % 2 == 0)
        bl = 2 * PiL + (c - 1) * Xc[L_ - 1] - 1 if (L_ - 1) % 2 else c * Xc[L_ - 1] + E0 + c
        for j in range(1, L_ - 2):
            h = max(range(j + 1), key=lambda i: (ns[i], -i))
            for s in range(j + 1, L_):
                Q3 = domains.pr(ns, s + 1, L_ - 1)
                e3 = Xc[L_ - 1] - Q3 * Xc[s]
                Zp = Xc[L_ - 1] - Q3 * (Xc[s - 1] - 1) - (0 if (L_ - 1) % 2 else 1)
                Y = 2 * (ns[j] + 1) * Xc[j - 1]
                R = (c + 1) * Zp + Y
                Pj = domains.pr(ns, j + 1, L_ - 1)
                K = 2 * (c + 1) * (Pj - 1) + c
                if (j + s) % 5 == trial % 5:     # the chart atoms (lib/wlemma.Path, lib/d1g.raw_atoms) against the definitions
                    def segp(a, b):
                        e_, g_ = 0, 0
                        for t in range(a, b + 1):
                            e_, g_ = ((ns[t] + 1) * e_ + ns[t], (ns[t] + 1) * g_) if t % 2 else ((ns[t] + 1) * e_, (ns[t] + 1) * g_ + ns[t])
                        return e_ + 0 * z1, g_ + 0 * z1
                    items = [('g', 'P', *segp(0, j - 1)), ('t', 'j', j % 2, ns[j] + 0 * z1), ('g', 'Mid', *segp(j + 1, s - 1)),
                             ('t', 's', s % 2, ns[s] + 0 * z1), ('g', 'S2', *segp(s + 1, L_ - 1))]
                    Pth = Path(ctx1, items, (L_ - 1) % 2, c + 0 * z1)
                    ts_ = Pth.t['s']
                    Lf = Pth.last() if (L_ - 1) % 2 else Pth.c * Pth.XL + Pth.c - 1 + ((2 * ts_['Pi'] - ts_['Xm1']) if s == L_ - 1 else (2 * ts_['Pi'] * (ts_['n'] + 1) - ts_['X']))
                    ra = raw_atoms(Pth, Lf, 'j')
                    iv = lambda p_: int(p_.coeffs()[0]) if not p_.is_zero() else 0
                    want = dict(Y=Y, R=R, Xj=Xc[j], Pj=Pj, Q3=Q3, e3=e3, c=c)
                    check(all(iv(ra[k]) == v_ for k, v_ in want.items()), f'REGRESS: chart atoms {ns} {j} {s}')
                    check(iv(Pth.beta('s')) == rl[s][0] and iv(Pth.beta('j')) == rl[j][0], f'REGRESS: chart forms {ns} {j} {s}')
                    check(iv(Lf) <= bl and ((L_ - 1) % 2 == 0 or iv(Lf) == bl), f'REGRESS: last form <= beta_last {ns} {j} {s}')
                    natoms += 1
                for eps in ((0,) if (L_ - 1) % 2 and s % 2 == 0 and ns[s] == 1 else (1,)):   # eps = 0 only for n_s = 1
                    Dl = (c + 1) * eps * Q3 if (L_ - 1) % 2 else 2 * (c + 1) * e3
                    W1 = Fraction(max(rl[h][0], rl[s][0], bl))
                    Gv = Y * Y + Y * (W1 - R) + W1 * (W1 - R + Dl) - K * Xc[j] * (1 + Y / W1)
                    check(Gv >= 0 and 2 * W1 - R + Y + Dl >= 0, f'REGRESS: G >= 0 {ns} {j} {s}')
                    rel = Gv / (W1 * W1)
                    minrel = rel if minrel is None else min(minrel, rel)
                    nreg += 1
    led.append(dict(id='NX-REGRESS', status='REGRESSION', what=f'{nreg} explicit (path, j, s, eps) cases: G >= 0 at max(beta_h, beta_s, '
                    f'beta_last) (smallest G / W1^2 = {float(minrel):.4f}); chart atoms Y, R, X_j, P_j, Q3, e3, c and the forms beta_s, '
                    f'beta_j, last form of lib/wlemma.Path = the definitions in {natoms} cases'))
    print(f'REGRESS: {nreg} cases, {natoms} chart-atom checks ({time.time() - t00:.0f}s)', flush=True)
    # ------------------------------------------------------------ REGIONS m1, m2
    tot, nleaves, stat = 0, 0, {}
    for mode in ('m1', 'm2'):
        a, b, st = regions(mode, Pool)
        tot += a; nleaves += b
        for k, v in st.items():
            stat[k] = stat.get(k, 0) + v

    # ------------------------------------------------------------ VALUE model + SIX
    cfs = exit_configs()
    check(len(cfs) == 24, 'configurations: 24')
    n_six = 0
    with Pool(2) as pool:
        for lab, err, info in pool.imap_unordered(run_cf, cfs):
            check(err is None, f'{err} {lab}')
            n_six += len(info['used'])
    led.append(dict(id='NX-VALUE', status='ANALYTIC_PROOF', what='the four tight parts: model value = W1^2 V in 24 configurations; '
                    'V W1 = G(W1 - R), G increasing for 2 W1 >= R - Y - Delta, M G(M - R) = H, G >= G2 when M >= Y'))
    led.append(dict(id='NX-SIX', status='ANALYTIC_PROOF', what=f'the six other parts: {n_six} (configuration, part, block) '
                    'tests with nonnegative coefficients on a rule-form domain'))
    print(f'VALUE model, SIX: {len(cfs)} configurations, {n_six} block tests ({time.time() - t00:.0f}s)', flush=True)

    # ------------------------------------------------------------ REGIONS m3
    a, b, st = regions('m3', SpawnPool)
    tot += a; nleaves += b
    for k, v in st.items():
        stat[k] = stat.get(k, 0) + v
    led.append(dict(id='NX-REGIONS', status='ANALYTIC_PROOF', what=f'MONO and G2 (M >= Y) or H >= 0: {tot} layouts (m1, m2, m3 x A, B, C), '
                    f'{nleaves} leaves ({", ".join(f"{k} {v}" for k, v in sorted(stat.items()))}), re-checked with the verifier formulas; '
                    'branching on integer parameters only'))

    json.dump(led, open(os.path.join(OUT, 'ledger_nonexit.json'), 'w'), indent=1)
    print(f'VERIFIED ({time.time() - t00:.0f}s)')
