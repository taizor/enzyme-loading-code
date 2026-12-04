"""v2.14+: charts for row C157_d1 (Proposition S134, non-exit letters of kind (d)), independently of code/.

A chart is a path skeleton from tier 0 to tier L - 1: explicit tiers (h, j, j + 1, s) and segments between them, each
segment a pair (Q, e) (product of n + 1, odd X offset: X after = Q X before + e) in one of the modes

    any   Q = 1 + E + G, e = E            (possibly empty)          ne0  Q = 2 + E + G, e = E   (nonempty, e <= Q - 2)
    ne1   Q = 2 + E + G, e = Q - 1        (nonempty, e = Q - 1)      empty Q = 1, e = 0
    one_o / one_e  one tier ending odd / even;  multi_o / multi_e  at least two tiers ending odd / even (lib/exitd.py)
    ones_ee, ones_eo, ones_oe, ones_oo  a segment of ones (any length >= 0 / >= 1, see ONES) with exact offsets

Tier 0 starts from X_{-1} = 1 (X_0 = n_0 + 1). The X chain, Pi, d_i = X_{i-1} - Pi_i + [i odd], M_i, the rule forms
beta_i at the exposed tiers (lib/exitd.beta_form) and the last forms are exact polynomials (python-flint).
"""
import flint
import exitd as XD

SEGMODES = ('any', 'ne0', 'ne1', 'empty', 'one_o', 'one_e', 'multi_o', 'multi_e')


class Chart:
    def __init__(self, items, lodd, extra_vars=()):
        """items: list of ('t', name, parity, min size) or ('s', name, mode); the last item ends at tier L - 1.
        lodd: parity of L - 1. A final tier L of size c = 1 + C is always present."""
        names = []
        for it in items:
            if it[0] == 't':
                names.append('n_' + it[1])
            else:
                names += ['E_' + it[1], 'G_' + it[1]]
        names += ['C', 'w'] + list(extra_vars)
        self.names = tuple(names)
        self.ctx = flint.fmpz_mpoly_ctx.get(self.names, 'lex')
        self.g = dict(zip(self.names, self.ctx.gens()))
        self.items, self.lodd = items, lodd
        one = self.ctx.from_dict({(0,) * len(names): 1})
        self.one = one
        X, Pi = one, one                 # X_{-1} = 1, Pi before tier 0 = 1
        self.tiers = {}
        factors = []
        for it in items:
            if it[0] == 't':
                _, nm, par, mn = it
                nv = mn + self.g['n_' + nm]
                rec = dict(n=nv, par=par, Xm1=X, Pi=Pi)
                X = (nv + 1) * X + (nv if par else 0)
                Pi = Pi * (nv + 1)
                rec['X'] = X
                rec['idx'] = len(factors)
                self.tiers[nm] = rec
                factors.append(nv + 1)
            else:
                Q, e = self.seg(it[1], it[2])
                X = Q * X + e
                Pi = Pi * Q
                factors.append(Q)
        self.XL, self.PiL, self.factors = X, Pi, factors
        self.c = 1 + self.g['C']

    def seg(self, nm, mode):
        E, G, one = self.g['E_' + nm], self.g['G_' + nm], self.one
        if mode == 'any':
            return 1 + E + G, E
        if mode == 'ne0':
            return 2 + E + G, E
        if mode == 'ne1':
            return 2 + E + G, 1 + E + G
        if mode == 'empty':
            return one, 0 * one
        if mode == 'le_h':                # every tier <= n_h = m: (Q - 1, e) in the cone of (1, 0) and (m + 2, m + 1)
            m = 1 + self.g['n_h']
            return 1 + E + (m + 2) * G, (m + 1) * G
        if mode == 'one_o':
            return 2 + E, 1 + E
        if mode == 'one_e':
            return 2 + E, 0 * one
        if mode == 'multi_o':
            return 4 + E + G, 1 + E
        if mode == 'multi_e':
            return 4 + E + G, 2 + E
        raise ValueError(mode)

    def after(self, nm):
        """prod of the factors after the exposed tier nm (to L - 1)"""
        p = self.one
        for f in self.factors[self.tiers[nm]['idx'] + 1:]:
            p = p * f
        return p

    def X_after(self, nm):
        return self.tiers[nm]['X']

    def beta(self, nm):
        t = self.tiers[nm]
        q = dict(c=self.c, XL=self.XL, lodd=self.lodd)
        di = t['Xm1'] - t['Pi'] + (1 if t['par'] else 0)
        return XD.beta_form(q, t['n'], self.after(nm), t['Pi'], di, t['X'])

    def last(self, s_name=None, s2_mode=None):
        """W + 1 lower bound from the last forms: T odd beta_L = 2 Pi_L + (c - 1) X_{L-1} - 1; T even beta_main >=
        c X_{L-1} + c - 1 + (2 Pi_s (b + 1) - X_s) (S2 nonempty) or + (2 Pi_s - X_{s-1}) (S2 empty, s = L - 1)"""
        c = self.c
        if self.lodd:
            return 2 * self.PiL + (c - 1) * self.XL - 1
        t = self.tiers[s_name]
        if s2_mode == 'empty':
            return c * self.XL + c - 1 + 2 * t['Pi'] - t['Xm1']
        return c * self.XL + c - 1 + 2 * t['Pi'] * (t['n'] + 1) - t['X']
