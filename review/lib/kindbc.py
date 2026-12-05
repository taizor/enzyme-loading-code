"""v2.17: kinds (b) and (c) of Proposition S131 (rows C157_b4, C157_btop, C157_cb3, C157_cb12, C157_cpre, C157_charts),
independently of code/ (notes/KIND_BC.md).

Model. A generator of kind (b) is D_{G,V} c for a last column c without KP part and a word on tiers j + 1..L - 1; of kind
(c) it is D_{G,V} c_dead + rho_bar c_kp (zeta, 1) for a column with KP part and an all-C_0 word (Lemma S99); the U and K
blocks see the dead part only. Alternating words are core and pure carrier words are convex combinations of core generators
(Lemma S126). Every other word has a last non-carrier letter, on a tier f (j + 1 <= f <= L - 1), followed by carriers; by
Lemmas S127, S128, S130 and Corollary S129 (verify_transport.py) r' at L - 1 lies in the interval of Lemma S127 with
kappa_{L-1} <= 2 rho (P - 1), shrunk on both sides by
    kind (b):  (D (X_{f-1} - 1) - 1) Q3           (Lemma S128, any non-carrier),
    kind (c):  k D (X_{f-1} - 1) Q3, k = 1 (n_f = 1), 2 (n_f >= 2)   (Lemma S130, C_0 non-carriers),
Q3 = prod_{f < i <= L - 1} (n_i + 1). With f in the role of s, the exit configurations of lib/exitd.py parametrize every
(path, j, f), and the value of a (column, block) part times W1^2 is W1^2 lead + so rho W1^2 oth + x2 end (lib/exitd).

Kind (c), the four tight parts (last-247 U, last-181 K, last-255 U, last-175 K): the value is V of lib/d1g with Delta = 0 and
Z' replaced by Z_c = Z' - [n_f >= 2] (X_{f-1} - 1) Q3, so R_c = (c + 1) Z_c + Y. The layouts of lib/d1g are reused with
e3 := 0, eps := 0 (Delta = 0), R := R_c, and in case H the range of n_f split into n_f = 1 and 2 <= n_f <= n_h.
"""
import json, os
import sympy as sp
import exitd as X
import core_d as K
import d1g

R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def columns(kind):
    """kind 'b': last columns without KP part; 'c': with KP part (dead part cv[0:6])"""
    db = K.load_db()
    gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
    out = []
    for ci, cv in K.last_cols(db, set(gc['types']['last']['generators'])):
        cv = [sp.expand(sp.sympify(e)) for e in cv]
        haskp = not all(e == 0 for e in cv[6:])
        if haskp == (kind == 'c'):
            out.append((ci, cv))
    return out


def posnw(e):
    """e(n, W) >= 0 for n >= 1, W >= n (coefficients in n - 1, W - n)"""
    Nn, Ww = sp.symbols('Nn Ww', nonnegative=True)
    e = sp.expand(sp.sympify(e).subs({K.n: 1 + Nn, K.W: 1 + Nn + Ww}))
    return e == 0 or all(c >= 0 for c in sp.Poly(e, Nn, Ww).coeffs())


def sides(cv, blk):
    """(indices of lead, other, x2), sign of the r1 term, whether x2 >= 0 (lower end of the interval)"""
    ix = (0, 1, 2) if blk == 'U' else (4, 3, 5)
    so = -1 if posnw(cv[ix[1]]) else 1
    return ix, so, posnw(cv[ix[2]])


def part_value(cf, q, W1, cv, blk, kind, k=1, info=None):
    """W1^2 times the minimum of the part over r1 in [-rho, rho] and r' in the shrunk interval at L - 1"""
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
    if kind == 'b':
        sh = (DW * W1 * (q['Xsm1'] - 1) - W1 * W1) * q['Q2']
    else:
        sh = k * DW * W1 * (q['Xsm1'] - 1) * q['Q2']
    ix, so, low = info if info else sides(cv, blk)
    col = [X.ev(cv[i], c, Wf) for i in ix]
    lead, oth, x2 = col
    lo_end, hi_end = (-An, Bn) if blk == 'U' else (-Bn, An)
    end = lo_end + sh if low else hi_end - sh
    return W1 * W1 * lead + so * rW * oth + x2 * end, dict(DW=DW, rW=rW)


def exit_configs_f():
    """the 20 configurations with f in the role of s (no eps split; n_f >= 1 free; J1 = specializations)"""
    out = []
    for cf in X.configs():
        if not X.feasible(cf) or cf['J1']:
            continue
        subs = [cf]
        if cf['PARAM'] == 'II' and not cf['lodd']:
            subs = [dict(cf, s2='ne0'), dict(cf, s2='ne1')] + ([dict(cf, s2='empty')] if not cf['sodd'] else [])
        out += [dict(c2, eps=1) for c2 in subs]
    return out


# ---------------------------------------------------------------- kind (c) layouts (lib/d1g charts, Delta = 0, R_c)
def layouts_c(MODE, REG):
    """the d1g layouts with eps = 1 only (eps is unused: Delta = 0), case H split by n_f = 1 ('one') or n_f >= 2 ('two')"""
    for L in d1g.layouts(MODE, REG):
        if L['eps'] != 1:
            continue
        if L['case'] == 'H':
            yield dict(L, nf='one')
            if MODE != 'm1':
                yield dict(L, nf='two')
        else:
            yield dict(L, nf='two')


def label_c(L):
    return d1g.label(L) + ' nf=' + L['nf']


def build_c(L):
    """path, groups, tau, raw atoms per form (R = R_c, e3 = 0), the name of tier j"""
    P, groups, tau, forms, jn, eps = d1g.build(L)
    m = {'m1': 1 + 0 * d1g.one, 'm2': 2 + 0 * d1g.one, 'm3': 3 + d1g.g['M']}[L['MODE']]
    raws = {}
    for k, Mf in forms.items():
        A = d1g.raw_atoms(P, Mf, jn)
        if L['nf'] == 'two':
            A['R'] = A['R'] - (P.c + 1) * (P.t['s']['Xm1'] - 1) * P.after('s')
        A['e3'] = 0 * A['e3']
        raws[k] = A
    if L['case'] == 'H':
        gens = list(d1g.ctx.gens())
        if L['nf'] == 'one':          # n_f = 1: substitute b = 1, drop the group of b
            gens[d1g.IX['b']] = 1 + 0 * d1g.one
            raws = {k: {a: v.compose(*gens) for a, v in A.items()} for k, A in raws.items()}
            groups = [gr for gr in groups if str(gr[2]) != 'ub']
        else:                         # 2 <= n_f <= m
            groups = [(gr[0], (2 + d1g.g['ub'] * m,), gr[2]) if str(gr[2]) == 'ub' else gr for gr in groups]
    tau = d1g.one
    for _, _, u in groups:
        tau = tau * (1 + u)
    return P, groups, tau, raws, jn


def certify_c(L, opts=None):
    P, groups, tau, raws, jn = build_c(L)
    o = dict(d1g.MODE_OPTS[L['MODE']])
    if opts:
        o.update(opts)
    maxdepth = o.pop('maxdepth')
    x = 'h' if L['case'] == 'H' else 's'
    order = [x] + [k for k in ('h', 's', 'L') if k != x]
    As = {k: {a: d1g.homog_atom(v, groups) for a, v in A.items()} for k, A in raws.items()}
    leaves = []
    ok = d1g.bb(As, tau, P.lodd, 0, order, 0, maxdepth, [], leaves, **o)
    return ok, leaves
