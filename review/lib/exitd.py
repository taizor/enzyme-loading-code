"""v2.14 Priority B: the exit generators of Proposition S132 (kind (e), row C157_e) and the exit letters of kind (d) in
Proposition S134 (row C157_d2), independently of code/ (notes/C157_D2.md).

Configuration (one rise tier j <= L - 3, the exit tier s, j + 1 <= s <= L - 1):
  prefix   tier 0 (n0 = 1 + N0) and tiers 1..j-1 as one segment (Pi = 1 + S0 + S1, odd offset S0); J1: j = 1 (no segment)
  tier j   a = 1 + A
  PARAM II (s >= j + 2): tier j + 1 (n1 = 1 + N1), the segment S1 = tiers j + 2..s - 1 (Q1 = 1 + E1 + G1, e1 = E1)
  PARAM I  (s = j + 1)
  tier s   b = 1 + B (any size: s is not required to be the largest suffix tier)
  S2       tiers s + 1..L - 1: PARAM II any segment (Q2 = 1 + E2 + G2, e2 = E2); PARAM I nonempty: one tier
           (odd L - 1: Q2 = 2 + E2, e2 = Q2 - 1; even: e2 = 0) or at least two tiers (Q2 = 4 + E2 + G2; ending odd:
           e2 = 1 + E2; ending even: e2 = 2 + E2)
  tier L   c = 1 + C;   W + 1 = (domain form) + w.
A segment's (Q, e) is its product of (n + 1) and its odd X offset (X after = Q X before + e); 0 <= e <= Q - 1 always.
Every quantity is a polynomial with integer coefficients in these variables (python-flint), after multiplying by
W1 = W + 1 where needed: D W1 = W1 + 2 (a + 1) X_{j-1}, rho W1^2 = D W1 X_j.
"""
import itertools, json, os
import flint
import sympy as sp
import core_d as K

NAMES = ('A', 'N0', 'S0', 'S1', 'N1', 'E1', 'G1', 'B', 'E2', 'G2', 'C', 'w')
CTX = flint.fmpz_mpoly_ctx.get(NAMES, 'lex')
G = dict(zip(NAMES, CTX.gens()))
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def configs():
    """the 24 configurations: PARAM II (8 parities of j, s, L - 1; 4 with J1), PARAM I (j, L - 1 parities x one/multi; J1)"""
    out = []
    for jo, so, lo in itertools.product((1, 0), repeat=3):
        out.append(dict(PARAM='II', jodd=jo, sodd=so, lodd=lo, J1=False))
    for so, lo in itertools.product((1, 0), repeat=2):
        out.append(dict(PARAM='II', jodd=1, sodd=so, lodd=lo, J1=True))
    for jo, lo, m in itertools.product((1, 0), (1, 0), ('one', 'multi')):
        out.append(dict(PARAM='I', jodd=jo, sodd=1 - jo, lodd=lo, s2=m, J1=False))
        if jo == 1:
            out.append(dict(PARAM='I', jodd=jo, sodd=1 - jo, lodd=lo, s2=m, J1=True))
    return out


def feasible(cf):
    """PARAM I with one tier in S2 has L - 1 = j + 2, so L - 1 has the parity of j; the other parity is impossible"""
    return not (cf['PARAM'] == 'I' and cf['s2'] == 'one' and cf['lodd'] != cf['jodd'])


def label(cf):
    return ' '.join(f'{k}={v}' for k, v in cf.items())


def quantities(cf):
    """the exact quantities of a configuration (flint polynomials)"""
    one = CTX.from_dict({(0,) * len(NAMES): 1})
    a, n0, b, c = 1 + G['A'], 1 + G['N0'], cf.get('bmin', 1) + G['B'], 1 + G['C']
    if cf['J1']:
        PI0, off0 = one, 0 * one
    else:
        PI0, off0 = 1 + G['S0'] + G['S1'], G['S0']
    Xjm1 = (n0 + 1) * PI0 + off0                  # X_{j-1} (X_0 = n0 + 1)
    Pij = (n0 + 1) * PI0                          # Pi_j = pr(0, j - 1)
    Xj = (a + 1) * Xjm1 + (a if cf['jodd'] else 0)
    Pij1 = Pij * (a + 1)
    if cf['PARAM'] == 'II':
        n1 = 1 + G['N1']
        Xj1 = (n1 + 1) * Xj + (n1 if not cf['jodd'] else 0)       # tier j + 1 has the other parity
        Q1, e1 = 1 + G['E1'] + G['G1'], G['E1']
        Xsm1 = Q1 * Xj1 + e1
        Pis = Pij1 * (n1 + 1) * Q1
        Qp = (n1 + 1) * Q1                        # prod_{j < k < s}(n_k + 1)
    else:
        Xsm1, Pis, Qp = Xj, Pij1, one
    if cf['PARAM'] == 'II' and cf.get('s2', 'any') == 'any':
        Q2, e2 = 1 + G['E2'] + G['G2'], G['E2']
    elif cf['s2'] == 'empty':                     # s = L - 1
        Q2, e2 = one, 0 * one
    elif cf['s2'] == 'ne0':                       # nonempty, e2 <= Q2 - 2
        Q2, e2 = 2 + G['E2'] + G['G2'], G['E2']
    elif cf['s2'] == 'ne1':                       # nonempty, e2 = Q2 - 1
        Q2 = 2 + G['E2'] + G['G2']
        e2 = Q2 - 1
    elif cf['s2'] == 'one':
        Q2 = 2 + G['E2']
        e2 = Q2 - 1 if cf['lodd'] else 0 * one
    else:
        Q2 = 4 + G['E2'] + G['G2']
        e2 = 1 + G['E2'] if cf['lodd'] else 2 + G['E2']
    Xs = (b + 1) * Xsm1 + (b if cf['sodd'] else 0)
    XL = Q2 * Xs + e2                             # X_{L-1}
    P = Qp * (b + 1) * Q2                         # prod_{j < k <= L - 1}(n_k + 1)
    ds = Xsm1 - Pis + (1 if cf['sodd'] else 0)    # d_s = X_{s-1} - Pi_s + [s odd]
    Es = e2 if cf['lodd'] else Q2 - 1 - e2        # the parity sum of S2 of the parity of L - 1
    beta_s = b * Q2 * (Pis * (c + 2) + ds * c) + c * Es + Q2 - 1
    PiL = Pis * (b + 1) * Q2
    # last forms (premise S112-S113-LAST): T odd (L - 1 odd): W + 1 >= beta_L = 2 Pi_L + (c - 1) X_{L-1} - 1;
    # T even: W + 1 >= n_L X_{L-1}
    blast = (c - 1) * XL + 2 * PiL - 1 if cf['lodd'] else c * XL
    # T even, W + 1 >= beta_main = c X_{L-1} + c - 1 + (2 Pi_L - X_{L-1})/(n_{L-1} + 1) (EXIT-LASTEVEN): the quotient is
    # 2 Pi_s - X_{s-1} for S2 empty, and >= 2 Pi_s (b + 1) - X_s for S2 nonempty (n_{L-1} + 1 <= Q2, e2 < Q2, integer)
    bmain = None
    if not cf['lodd'] and cf.get('s2') == 'empty':
        bmain = c * XL + c - 1 + 2 * Pis - Xsm1
    elif not cf['lodd'] and cf.get('s2') in ('ne0', 'ne1', 'one', 'multi'):
        bmain = c * XL + c - 1 + 2 * Pis * (b + 1) - Xs
    return dict(lodd=cf['lodd'], a=a, n0=n0, b=b, c=c, Xjm1=Xjm1, Pij=Pij, Xj=Xj, Xsm1=Xsm1, Pis=Pis, Qp=Qp, Q2=Q2, e2=e2, Xs=Xs, XL=XL, P=P,
                ds=ds, Es=Es, beta_s=beta_s, blast=blast, PiL=PiL, bmain=bmain)


def scaled(q, dom):
    """W1, D W1, rho W1^2, the U interval ends at L - 1 times W1^2 (A, B), E W1^2 (the kind (e) lower bound)"""
    W1 = q[dom] + G['w']
    DW = W1 + 2 * (q['a'] + 1) * q['Xjm1']
    rW = DW * q['Xj']                             # rho W1^2
    kap = 2 * (q['P'] - 1) * rW                   # kappa_{L-1} W1^2 <= 2 rho (P - 1) W1^2 (verify_transport KAPPA)
    lodd = q['lodd']
    XL = q['XL']
    if lodd:
        An, Bn = DW * W1 * XL + kap, DW * W1 * (XL - 1) + kap
    else:
        An, Bn = DW * W1 * (XL - 1) + kap, DW * W1 * XL + kap
    b = q['b']
    Ee = W1 * W1 * (W1 - 1 - b) - (b + 2) * rW - b * (DW * W1 * q['Xsm1'] + 2 * (q['Qp'] - 1) * rW)
    return dict(W1=W1, DW=DW, rW=rW, An=An, Bn=Bn, Ee=Ee)


def nonneg(p):
    return p.is_zero() or min(int(x) for x in p.coeffs()) >= 0


def columns():
    """the 16 last generator columns with a KP part, as functions of (c, W) (flint)"""
    db = K.load_db()
    gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
    out = []
    for ci, cv in K.last_cols(db, set(gc['types']['last']['generators'])):
        cv = [sp.expand(sp.sympify(e)) for e in cv]
        if all(e == 0 for e in cv[6:]):
            continue
        out.append((ci, cv))
    return out


def ev(e, c, W):
    """a polynomial in (n, W) at n = c, W (flint)"""
    e = sp.expand(e)
    if e == 0:
        return 0 * c
    tot = 0 * c
    for (i, k), co in sp.Poly(e, K.n, K.W).terms():
        tot = tot + int(co) * c ** i * W ** k
    return tot


def beta_form(q, ni, Mi, Pii, di, Xi):
    """the internal rule form beta_i = n_i M_i (Pi_i (c + 2) + d_i c) + c E_i + M_i - 1 (E_i: the parity sum of the parity
    of L - 1 over the tiers after i, from O = X_{L-1} - M_i X_i)"""
    c = q['c']
    O = q['XL'] - Mi * Xi
    E = O if q['lodd'] else Mi - 1 - O
    return ni * Mi * (Pii * (c + 2) + di * c) + c * E + Mi - 1


def all_domains(cf, q):
    """beta_0, beta_j, beta_{j+1} (PARAM II), beta_s and the last form, as lower bounds of W + 1"""
    one = CTX.from_dict({(0,) * len(NAMES): 1})
    a, n0 = q['a'], q['n0']
    PI0 = one if cf['J1'] else 1 + G['S0'] + G['S1']
    out = dict(beta_s=q['beta_s'], blast=q['blast'])
    if q['bmain'] is not None:
        out['bmain'] = q['bmain']
    out['beta_0'] = beta_form(q, n0, PI0 * (a + 1) * q['P'], one, 0 * one, n0 + 1)
    out['beta_j'] = beta_form(q, a, q['P'], q['Pij'], q['Xjm1'] - q['Pij'] + (1 if cf['jodd'] else 0), q['Xj'])
    if cf['PARAM'] == 'II':
        n1 = 1 + G['N1']
        Q1 = 1 + G['E1'] + G['G1']
        Xj1 = (n1 + 1) * q['Xj'] + (n1 if not cf['jodd'] else 0)
        Pij1 = q['Pij'] * (a + 1)
        out['beta_j1'] = beta_form(q, n1, Q1 * (q['b'] + 1) * q['Q2'], Pij1, q['Xj'] - Pij1 + (0 if cf['jodd'] else 1), Xj1)
    return out
