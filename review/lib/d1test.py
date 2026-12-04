"""v2.14+: the C157_d1 test polynomials on the charts of lib/d1chart.py (exploration and verifier)."""
import itertools
import sympy as sp
import core_d as K
import exitd as XD
from d1chart import Chart

PARTS = None


def parts():
    """the 10 (column, block) parts: (name, block, lead, oth, x2 as sympy in n, W, worst sign of r1, x2 >= 0)"""
    global PARTS
    if PARTS is None:
        Nn, Ww = sp.symbols('Nn Ww', nonnegative=True)
        def pos(e):
            e = sp.expand(sp.sympify(e).subs({K.n: 1 + Nn, K.W: 1 + Nn + Ww}))
            return e == 0 or all(c >= 0 for c in sp.Poly(e, Nn, Ww).coeffs())
        out = []
        for ci, cv in XD.columns():
            for blk in ('U', 'K'):
                xb = cv[0:3] if blk == 'U' else cv[3:6]
                if all(e == 0 for e in xb):
                    continue
                ix = (0, 1, 2) if blk == 'U' else (4, 3, 5)
                lead, oth, x2 = (cv[i] for i in ix)
                assert pos(oth) or pos(-oth)
                assert pos(x2) or pos(-x2)
                out.append((ci, blk, lead, oth, x2, -1 if pos(oth) else 1, pos(x2)))
        PARTS = out
    return PARTS


def configs():
    """the C157_d1 charts: h (first largest tier of 0..j) at j or before j; s = j + 1 (I) or s >= j + 2 (II);
    S2 empty (II, s = L - 1) or nonempty (ne0 / ne1); epsilon split for T odd, s even"""
    out = []
    for hpos in ('j', 'pre'):
        for hp, jp, sp_, lp in itertools.product((0, 1), repeat=4):
            if hpos == 'j' and hp != jp:
                continue
            for mid in ('I', 'II0', 'II1'):
                if mid == 'I' and sp_ != 1 - jp:
                    continue
                s2s = ['ne0', 'ne1'] + (['empty'] if (mid != 'I' and sp_ == lp) else [])
                for s2 in s2s:
                    eps = [('b2', 1), ('b1', 0)] if (lp == 1 and sp_ == 0) else [('b1', 1)]
                    for bm, ep in eps:
                        out.append(dict(hpos=hpos, hp=hp, jp=jp, sp=sp_, lp=lp, mid=mid, s2=s2, bmin=2 if bm == 'b2' else 1, eps=ep))
    return out


def label(cf):
    return ' '.join(f'{k}={v}' for k, v in cf.items())


def chart(cf):
    items = []
    if cf['hpos'] == 'pre':
        items += [('s', 'P0', cf.get('pm', 'any')), ('t', 'h', cf['hp'], 1), ('s', 'P1', cf.get('pm', 'any')), ('t', 'j', cf['jp'], 1)]
    else:
        items += [('s', 'P0', 'any'), ('t', 'j', cf['jp'], 1)]
    if cf['mid'] != 'I':
        items.append(('s', 'M', 'ne0' if cf['mid'] == 'II0' else 'ne1'))
    items.append(('t', 's', cf['sp'], cf['bmin']))
    items.append(('s', 'S2', cf['s2']))
    return Chart(items, cf['lp'])


def tests(cf, domains=('beta_s', 'beta_h', 'beta_j', 'last')):
    """{part: {domain: flint polynomial}} (value times W1^2) and the lead times W1^2"""
    ch = chart(cf)
    g = ch.g
    tj, ts = ch.tiers['j'], ch.tiers['s']
    dom = {}
    for d in domains:
        if d == 'beta_s':
            dom[d] = ch.beta('s')
        elif d == 'beta_j':
            dom[d] = ch.beta('j')
        elif d == 'beta_h' and 'h' in ch.tiers:
            dom[d] = ch.beta('h')
        elif d == 'last':
            dom[d] = ch.last('s', cf['s2'])
    a = tj['n']
    P = ch.after('j')
    Q3 = ch.after('s')
    e3 = ch.XL - Q3 * ts['X']
    out = {}
    for d, base in dom.items():
        W1 = base + g['w']
        Wf = W1 - 1
        DW = W1 + 2 * (a + 1) * tj['Xm1']
        rW = DW * tj['X']
        kap = 2 * (P - 1) * rW
        XL = ch.XL
        An, Bn = (DW * W1 * XL + kap, DW * W1 * (XL - 1) + kap) if cf['lp'] else (DW * W1 * (XL - 1) + kap, DW * W1 * XL + kap)
        sh = DW * W1 * (ts['Xm1'] - 1) * Q3
        extra = cf['eps'] * W1 * W1 * Q3 if cf['lp'] else 2 * e3 * W1 * W1
        for ci, blk, lead, oth, x2, so, x2pos in parts():
            L_, O_, X2 = (XD.ev(e, ch.c, Wf) for e in (lead, oth, x2))
            lo_end, hi_end = (-An, Bn) if blk == 'U' else (-Bn, An)
            if x2pos:
                end = lo_end + sh + (extra if blk == 'U' else 0)
            else:
                end = hi_end - sh - (extra if blk == 'K' else 0)
            out.setdefault((ci, blk), {})[d] = W1 * W1 * L_ + so * rW * O_ + X2 * end
    return out, ch
