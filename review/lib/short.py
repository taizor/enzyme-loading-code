"""v2.12 (Proposition S124 (b), rows P146b_c2, P146b_top, P146b_j1): the kind-(d) tails with a suffix of exactly two tiers
(j = L - 3). The suffix tiers are j + 1 (size n1) and L - 1 = j + 2 (size nm), so everything is explicit: the word of one
tier has the two exact similarities (-(n + 1), -n, 0), (-(n + 1), 0, -n) (Lemma S108 for k = 1, both coordinate orders),
the regions are the rule forms beta_j, beta_{j+1}, beta_{L-1} computed from the recurrences of notes/DOMAIN_LEMMA.md, and
the box values of Lemma S99 are exact rationals:
  top family (letter on tier L - 1, word S1 = tier j + 1): theta_{L-1} = (n_L + 1)/(W - n_L + 1), no rho;
  j1 family (letter on tier j + 1, word = tier L - 1):     theta_{j+1} = (theta_{L-1} + nm)/(W - nm + 1)
      = ((n_L + 1) + nm (W - n_L + 1))/((W - n_L + 1)(W - nm + 1)),  rho >= rho_bar = W - nm + 1 (Lemma S99, KP part).
A test linear in theta at theta = hn/hd and in rho >= rho_bar, e = A + B theta + (C + D theta) rho, holds for every
rho >= rho_bar iff E1 = hd C + hn D >= 0 and E0 = hd (A + C rho_bar) + hn (B + D rho_bar) >= 0 (hd > 0); both are linear in
e with coefficients free of theta and rho, so they commute with every linear combination used by the tests.
Prefix: the relaxation (Zt, D) of notes/TOP_PARAMETRIZATION.md section 4. j and T have the same parity (T = j + 4)."""
import itertools
import flint
import sympy as sp
import core_d as K
from core_d import singles, rises, last_cols, dead, n, a, c, m, W, G, V1, V2, T1, R1
import core_t
from c1 import Region

FAMILIES = ('top', 'j1')
CLASSES_B = [('odd', 'odd'), ('even', 'even')]          # T = j + 4
CASCADE_B = ['Bj', 'Bj1x', 'BL1x']


# ---------------------------------------------------------------- tails of the j1 family (twelve letters on tier j + 1)
def generators_j12(cols, sing, letters):
    """kind (d) of Lemma S99 with the letter l on tier j + 1 among the twelve letters and the word of one tier above it:
    D_l D_{G,V} c_dead + rho c_kp e_l(zeta), zeta at the four corners (+-T1, +-T1) (exits of FC and C1 only); as
    lib/core_d.generators_d with the twelve letters in place of the four"""
    out = []
    for ci, cv in cols:
        cv = [sp.sympify(e).subs(n, c) for e in cv]
        if all(e == 0 for e in cv[:6]) or all(e == 0 for e in cv[6:]):
            continue
        u0 = dead(cv, G, V1, V2)
        for nm in letters:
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


def tails_j12(db, mid_gens, last_gens):
    S = singles(db)
    R = rises(db, set(mid_gens))
    Cl = last_cols(db, set(last_gens))
    Gs = generators_j12(Cl, S, core_t.twelve(S))
    out = []
    for gl, g in Gs:
        gv = sp.Matrix(g)
        for rid, M in R:
            t = (M.subs(n, a) * gv).applyfunc(sp.expand)
            if any(e != 0 for e in t):
                out.append((gl, rid, list(t)))
    return S, R, Cl, Gs, out


def tails(family, db, mid_gens, last_gens):
    return core_t.tails_t(db, mid_gens, last_gens) if family == 'top' else tails_j12(db, mid_gens, last_gens)


def one_tier_sims(nw):
    """Lemma S108, k = 1: G = -(n + 1), p = n, q = 0, V = -(p, -q) in either coordinate order"""
    return [(-(nw + 1), -nw, 0 * nw), (-(nw + 1), 0 * nw, -nw)]


# ---------------------------------------------------------------- (C2): the three regions of Propositions S109/S121
def domain_short(mode, family):
    """variables (A, N1, N2, C, w): n_j = 1 + A, n_{j+1} = 1 + N1, n_{L-1} = 1 + N2, n_L = 1 + C; P = (n1 + 1)(nm + 1).
    The row symbol m is the size of the letter's tier: n_{L-1} (top) or n_{j+1} (j1); the word of one tier is the other."""
    C2 = flint.fmpz_mpoly_ctx.get(('A', 'N1', 'N2', 'C', 'w'), 'lex')
    A_, N1, N2, C_, w = C2.gens()
    av, n1, nm, cv = 1 + A_, 1 + N1, 1 + N2, 1 + C_
    P = (n1 + 1) * (nm + 1)
    Wd = {'gen': 4 * (cv + 1) * P * av, 'j1n1': P * av * (3 * cv + 4), 'j1n2': P * av * (4 * cv + 6)}[mode] - 1 + w
    QQ = (cv + 1) * P * av
    if mode == 'gen':
        coef = (Wd * QQ, 2 * QQ, 3 * (Wd + 1))
    else:
        Pi = 2 if mode == 'j1n1' else 3
        coef = (Wd, C2.from_dict({(0,) * 5: 2}), C2.from_dict({(0,) * 5: 3 * Pi}))
    letter, word = (nm, n1) if family == 'top' else (n1, nm)
    D = dict(ctx=C2, subs=(av, cv, Wd, letter), coef=coef, sims=one_tier_sims(word), family=family)
    if family == 'top':
        D.update(hn=cv + 1, hd=Wd - cv + 1, rho=None, lowfacts=dict(hd_minus_1=Wd - cv))
    else:
        D.update(hn=(cv + 1) + word * (Wd - cv + 1), hd=(Wd - cv + 1) * (Wd - word + 1), rho=Wd - word + 1,
                 lowfacts=dict(WmC=Wd - cv, Wmword=Wd - word))
    return D


class TesterShort:
    """(C2) for one region: a K row (c, d1, d2) at each similarity and sign is coef0 d1 - s1 coef1 c - s2 coef2 d2 =
    A + B theta + (C + D theta) rho; passes iff E1 >= 0 and E0 >= 0 by nonnegative coefficients (module docstring)"""

    def __init__(self, mode, family):
        self.D = domain_short(mode, family)
        self.C2 = self.D['ctx']
        self.Z = self.C2.from_dict({})
        self.C4 = flint.fmpz_mpoly_ctx.get(('a', 'c', 'W', 'm'), 'lex')
        self.cache = {}

    def split(self, f):
        parts = {}
        for mo, k in f.to_dict().items():
            gi = mo[4:7]
            if sum(gi) > 1 or mo[7] > 1 or mo[8] > 1:
                raise ValueError('a row is not affine in (G, V) or not bilinear in (T1, R1)')
            if mo[8] and self.D['rho'] is None:
                raise ValueError('a top-tier row depends on rho')
            g = 0 if sum(gi) == 0 else 1 + gi.index(1)
            parts.setdefault((g, mo[7], mo[8]), {})[mo[:4]] = int(k)
        out = {}
        for key, d in parts.items():
            kk = tuple(sorted(d.items()))
            if kk not in self.cache:
                self.cache[kk] = self.C4.from_dict(d).compose(*self.D['subs'], ctx=self.C2)
            out[key] = self.cache[kk]
        return out

    @staticmethod
    def pos(q):
        return q.is_zero() or min(q.coeffs()) >= 0

    def collapse(self, T):
        """T = {(t, r): poly} -> (E0, E1)"""
        Z, hn, hd, rb = self.Z, self.D['hn'], self.D['hd'], self.D['rho']
        A, B, C, D = (T.get(k, Z) for k in ((0, 0), (1, 0), (0, 1), (1, 1)))
        if rb is None:
            return hd * A + hn * B, Z
        E1 = hd * C + hn * D
        return hd * A + hn * B + rb * E1, E1

    def row(self, r):
        Z = self.Z
        parts = [self.split(r[1]), self.split(r[0]), self.split(r[2])]
        res = {}
        for si, sim in enumerate(self.D['sims']):
            Ls = []
            for P_, cf in zip(parts, self.D['coef']):
                T = {}
                for (g, t, rr), p in P_.items():
                    T[(t, rr)] = T.get((t, rr), Z) + (p if g == 0 else sim[g - 1] * p)
                E0, E1 = self.collapse(T)
                Ls.append((cf * E0, cf * E1))
            for s1 in (1, -1):
                for s2 in (1, -1):
                    E0, E1 = [Ls[0][i] - s1 * Ls[1][i] - s2 * Ls[2][i] for i in range(2)]
                    res[(si, s1, s2)] = 0 if (self.pos(E1) and self.pos(E0)) else -1
        return res


# ---------------------------------------------------------------- (C1): regions and the exact U-part test
def rule_beta(i, sz, XP, ZP, cv, jodd):
    """beta_{j+i} of Theorem 25 for the suffix tiers sz = [n_j, n_{j+1}, n_{L-1}] (L - 1 = j + 2), the prefix X^_j = XP,
    Z^_j = ZP and n_L = cv, by notes/DOMAIN_LEMMA.md: beta_k = n_k M_k (X^_k (c + 1) + Z^_k + c + 1 - c [k even]) + S_k,
    M_k = pr(k + 1, L - 1), S_k = sum_{k < u <= L-1} n_u w_u, w_u = (c + 1) M_u for u = L - 1 (mod 2), else M_u"""
    odd = lambda t: (jodd + t) % 2 == 1           # parity of tier j + t
    Xh, Zh = XP, ZP
    for t in range(i):
        Xh, Zh = (sz[t] + 1) * Xh + (sz[t] if odd(t) else 0), (sz[t] + 1) * Zh + (0 if odd(t) else sz[t])
    M = lambda u: (sz[u + 1] + 1) * M(u + 1) if u + 1 <= 2 else 1 + 0 * cv
    S = 0 * cv
    for u in range(i + 1, 3):
        S = S + sz[u] * ((cv + 1) * M(u) if u % 2 == 0 else M(u))    # u = L - 1 (mod 2) <=> u even (offset 2 = L - 1)
    return sz[i] * M(i) * (Xh * (cv + 1) + Zh + cv + 1 - (0 if odd(i) else 1) * cv) + S


class RegionShort(Region):
    """(C1) for the U parts of either family (j = L - 3). Variables (A, N1, N2, C, Zt, D, w); n_j = 1 + A,
    n_{j+1} = 1 + N1, n_{L-1} = 1 + N2, n_L = 1 + C, X' = Z' + 1 + D, Z' = 1 + Zt; W + 1 = B + w with B = beta_j (Bj),
    beta_{j+1} (Bj1x) or beta_{L-1} (BL1x). The test of lib/c1.Region (sided bounds, case analysis) on the collapsed
    form (E0, E1) of the module docstring."""
    VARS = ('A', 'N1', 'N2', 'C', 'Zt', 'D', 'w')

    def __init__(self, name, jodd, todd, family):
        if jodd != todd:
            raise ValueError('j = L - 3: j and T have the same parity')
        if family not in FAMILIES:
            raise ValueError(family)
        self.name, self.jodd, self.todd, self.family = name, jodd, todd, family
        self.ctx = flint.fmpz_mpoly_ctx.get(self.VARS, 'lex')
        A_, N1, N2, C_, Zt, D_, w = self.ctx.gens()
        av, n1, nm, cv = 1 + A_, 1 + N1, 1 + N2, 1 + C_
        ZP = 1 + Zt; XP = ZP + 1 + D_
        i = {'Bj': 0, 'Bj1x': 1, 'BL1x': 2}[name]
        self.B = rule_beta(i, [av, n1, nm], XP, ZP, cv, jodd)
        self.Wd = self.B - 1 + w
        letter, word = (nm, n1) if family == 'top' else (n1, nm)
        self.subs = (av, cv, self.Wd, letter)
        self.sims = one_tier_sims(word)
        if family == 'top':
            self.hn, self.hd, self.rho = cv + 1, self.Wd - cv + 1, None
        else:
            self.hn = (cv + 1) + word * (self.Wd - cv + 1)
            self.hd = (self.Wd - cv + 1) * (self.Wd - word + 1)
            self.rho = self.Wd - word + 1
        self.XP, self.ZP, self.Z = XP, ZP, self.ctx.from_dict({})
        self.tsodd = not jodd
        self.cache = {}
        self.RB = None
        import random
        rnd = random.Random(7)
        nv = len(self.VARS)
        self.pts = [(0,) * nv, (1,) * nv, (3,) * nv] + [tuple(rnd.choice((0, 1, 2, 5, 20)) for _ in range(nv)) for _ in range(5)]
        self.C4 = flint.fmpz_mpoly_ctx.get(('a', 'c', 'W', 'm', 'G', 'V1', 'V2'), 'lex')
        from collections import OrderedDict
        self.qcache, self.QMAX = OrderedDict(), 64

    def parts(self, f, sim):
        """the U-part polynomial at this similarity in collapsed form {(0, 0): E0, (0, 1): E1}"""
        d = {}
        for mo, k in f.to_dict().items():
            if mo[8] and self.rho is None:
                raise ValueError('a top-tier U part depends on rho')
            if mo[7] > 1 or mo[8] > 1:
                raise ValueError('a U part is not bilinear in (T1, R1)')
            d.setdefault((mo[7], mo[8]), {})[mo[:7]] = int(k)
        T = {}
        for key, dd in d.items():
            k2 = (tuple(sorted(dd.items())), sim)
            if k2 in self.qcache:
                self.qcache.move_to_end(k2)
            else:
                self.qcache[k2] = self.C4.from_dict(dd).compose(*self.subs, *self.sims[sim], ctx=self.ctx)
                if len(self.qcache) > self.QMAX:
                    self.qcache.popitem(last=False)
            T[key] = self.qcache[k2]
        Z = self.Z
        A, B, C, D = (T.get(k, Z) for k in ((0, 0), (1, 0), (0, 1), (1, 1)))
        if self.rho is None:
            return {(0, 0): self.hd * A + self.hn * B}
        E1 = self.hd * C + self.hn * D
        return {(0, 0): self.hd * A + self.hn * B + self.rho * E1, (0, 1): E1}

    def nonneg(self, e):
        return all(self.pos(e.get(k, self.Z)) for k in ((0, 0), (0, 1)))
