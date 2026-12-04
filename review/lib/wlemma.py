"""v2.15 (in progress): the threshold lemma R <= max(beta_h, beta_s, beta_last) on vertex charts (notes/C157_D2.md 6-7,
notes/CHARTS.md).

A path skeleton is a list of items ('t', name, parity, size) and ('g', name, e, g) (a segment given by its odd and even
X offsets); sizes and offsets are python-flint polynomials. From X_{-1} = 1 the X chain, Pi, d_i, the products after a tier,
the rule forms beta_i at the named tiers, the last forms and R are exact. Every one of them is affine in the offsets of each
segment and in each of the sizes n_j, n_s, n_L, so on a region conv(vertices) + cone(directions) it suffices to test the
vertices with the directions as free nonnegative parameters.
"""
import itertools
import flint


class Path:
    def __init__(self, ctx, items, lodd, c):
        self.ctx, self.items, self.lodd, self.c = ctx, items, lodd, c
        one = ctx.from_dict({(0,) * ctx.nvars(): 1})
        self.one = one
        X, Pi = one, one
        self.t, factors = {}, []
        for it in items:
            if it[0] == 't':
                _, nm, par, nv = it
                rec = dict(n=nv, par=par, Xm1=X, Pi=Pi, idx=len(factors))
                X = (nv + 1) * X + (nv if par else 0)
                Pi = Pi * (nv + 1)
                rec['X'] = X
                self.t[nm] = rec
                factors.append(nv + 1)
            else:
                _, nm, e, g = it
                Q = 1 + e + g
                X = Q * X + e
                Pi = Pi * Q
                factors.append(Q)
        self.XL, self.PiL, self.factors = X, Pi, factors

    def after(self, nm):
        p = self.one
        for f in self.factors[self.t[nm]['idx'] + 1:]:
            p = p * f
        return p

    def beta(self, nm):
        r = self.t[nm]
        Mi = self.after(nm)
        di = r['Xm1'] - r['Pi'] + (1 if r['par'] else 0)
        c = self.c
        O = self.XL - Mi * r['X']
        E = O if self.lodd else Mi - 1 - O
        return r['n'] * Mi * (r['Pi'] * (c + 2) + di * c) + c * E + Mi - 1

    def last(self, G_L2=None):
        """T odd: beta_L = 2 Pi_L + (c - 1) X_{L-1} - 1. T even: beta_main = c X_{L-1} + G + c with G = E_0(0, L - 2) given"""
        if self.lodd:
            return 2 * self.PiL + (self.c - 1) * self.XL - 1
        return self.c * self.XL + G_L2 + self.c

    def R(self, j='j', s='s'):
        rs = self.t[s]
        Q3 = self.after(s)
        Z = self.XL - Q3 * (rs['Xm1'] - 1)
        Zp = Z - (0 if self.lodd else 1)
        rj = self.t[j]
        return (self.c + 1) * Zp + 2 * (rj['n'] + 1) * rj['Xm1']


def nonneg(p):
    return p.is_zero() or min(int(x) for x in p.coeffs()) >= 0


def seg_regions(m, start_odd, end_odd, kind, S, T):
    """the vertex charts of a segment (odd offset e, even offset g): list of (label, e, g); S, T >= 0 direction parameters.
    'empty'; 'one' (one tier of size n in [1, m]: vertices n = 1, m); 'cone' (>= 2 tiers of size <= m: the region of
    notes/CHARTS.md, cone constraints of the end parity and first - other >= 1 (3 when start and end have the same parity));
    'free1' (>= 1 tier, any sizes: first - other >= 1, other >= 0)"""
    zero = 0 * S
    def orient(first, other):            # (e, g) from (first-parity offset, other offset)
        return (first, other) if start_odd else (other, first)
    if kind == 'empty':
        return [('empty', zero, zero)]
    if kind == 'one':
        return [(f'one{lab}',) + orient(n, zero) for lab, n in (('1', 1 + zero), ('m', m))]
    if kind == 'free1':                  # >= 1 tier, any sizes: first - other >= 1; even length: other >= 1, first >= 2
        if start_odd != end_odd:
            return [('free1',) + orient(2 + S + T, 1 + T)]
        return [('free1',) + orient(1 + S + T, T)]
    if kind == 'ones':                   # >= 2 tiers of ones: exact families (notes/CHARTS.md 2), v = S
        v = S
        # even length >= 2: v >= 1; odd length >= 3: v >= 2 (v runs through 1, 5, 21, ... and 2, 10, 42, ...)
        if end_odd:
            fams = [(1 + v, 2 + 2 * v), (5 + 2 * v, 2 + v)]      # (e, g): even length, odd length
        else:
            fams = [(2 + 2 * v, 1 + v), (2 + v, 5 + 2 * v)]
        out = []
        for k, (e_, g_) in enumerate(fams):
            length_even = (k == 0)
            if (start_odd == end_odd) == length_even:   # the length parity is fixed by the start and end parities
                continue
            out.append((f'ones{k}', e_ + zero, g_ + zero))
        return out
    if kind == 'cone':
        same = (start_odd == end_odd)
        # in (first, other) coordinates; vertices and rays (notes/CHARTS.md)
        if same:
            V = [(5, 2), (4 * m + 1, 2)]
            D = [(1, 1), (2 * m + 1, 1)]
        else:
            V = [(2, 1), (2 * m, 1)]
            D = [(1, 1), (2 * m, 1)]
        out = []
        for k, (f0, o0) in enumerate(V):
            f_ = f0 + D[0][0] * S + D[1][0] * T
            o_ = o0 + D[0][1] * S + D[1][1] * T
            out.append((f'coneV{k}',) + orient(f_, o_))
        return out
    raise ValueError(kind)
