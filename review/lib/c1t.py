"""v2.11 (P145 / Proposition S123 (C1)): the region class of the top-tier kind-(d) tails, built on lib/c1.Region (the
sided bounds, the strip test and the U-part test are inherited unchanged). Reusable for Proposition S124(a) (P146a, a
two-tier lower word: lower=2)."""
import flint
from c1 import Region
class RegionTop(Region):
    """Proposition S123 (C1): the U parts of the top-tier kind-(d) tails (lib/core_d.tails_t). The lower word S1 on tiers
    j + 1..L - 2 (at least three tiers) has bottom n1 = 1 + N1 and upper product P1'' = 4 + 2E + F with e1 = 1 + E
    (notes/SIMILARITY_LEMMA.md); P1 = (n1 + 1) P1'', p1 = n1 P1'' + e1, q1 = P1 - 1 - p1; its similarity is
    (-sg P1, -sg p1, sg q1) or (-sg P1, sg q1, -sg p1), sg = +1 iff j and T have the same parity. m = n_{L-1} = 1 + Mt;
    the whole word on tiers j + 1..L - 1 has P = (m + 1) P1, p = (m + 1) p1 + [L - 1 - j odd] m, q = P - 1 - p
    (notes/TOP_PARAMETRIZATION.md). theta_{L-1} = (n_L + 1)/(W - n_L + 1) exactly; no rho. Regions: Bj = beta_j,
    BL1x = beta_{L-1}, K3 (beta_L for odd T, <= beta - 1 for even T), Mix:3:4."""
    VARS = ('A', 'N1', 'E', 'F', 'Mt', 'C', 'Zt', 'D', 'w')

    def __init__(self, name, jodd, todd, rational=False, lower=3):
        """lower = 3: S1 has at least three tiers (Proposition S123, P145); lower = 2: exactly two tiers, so e1 = q_w = 0
        and P1'' = n_{j+2} + 1 = 2 + F (Proposition S124(a), P146a; E is then unused)"""
        if lower not in (2, 3):
            raise ValueError('lower word: 2 or at least 3 tiers')
        self.name, self.jodd, self.todd, self.lower = name, jodd, todd, lower
        kind = flint.fmpq_mpoly_ctx if rational else flint.fmpz_mpoly_ctx
        self.ctx = kind.get(self.VARS, 'lex')
        A_, N1, E_, F_, Mt, C_, Zt, D_, w = self.ctx.gens()
        n1, av, cv, mt = 1 + N1, 1 + A_, 1 + C_, 1 + Mt
        if lower == 3:
            PP1 = 4 + 2 * E_ + F_; e1 = 1 + E_
        else:
            PP1 = 2 + F_; e1 = 0 * E_
        P1 = (n1 + 1) * PP1; p1 = n1 * PP1 + e1; q1 = P1 - 1 - p1
        P = (mt + 1) * P1
        kodd = jodd != todd                                      # L - 1 - j odd
        p_ = (mt + 1) * p1 + (mt if kodd else 0); q_ = P - 1 - p_
        # prefix relaxation (notes/TOP_PARAMETRIZATION.md, section 4): everything depends on the prefix only through
        # X' = (n_0 + 1) Pi + S_0 and Z' = n_0 Pi + S_1; the image lies in {Z' = 1 + Zt, X' = Z' + 1 + D : Zt, D >= 0}
        # (Z' - 1 = n_0 Pi + S_1 - 1 >= 0, X' - Z' - 1 = 2 S_0 >= 0), so a test passing for all Zt, D >= 0 holds on the region
        ZP = 1 + Zt; XP = ZP + 1 + D_
        jo, je = (1, 0) if jodd else (0, 1)
        XL = XP * (av + 1) * P + jo * (av * P + q_) + je * p_     # X_{L-1}

        def dom(nm):
            if nm == 'Bj':
                suf = (cv + 1) * p_ + q_ if jodd != todd else p_ + (cv + 1) * q_
                return av * P * (XP * (cv + 1) + ZP + cv + 1 - je * cv) + suf
            if nm == 'BL1x':       # beta_{L-1} (notes/DOMAIN_LEMMA.md): X_{L-2} split at j, Z_{L-2} = 2 Pi_{L-1} - 1 - X_{L-2}
                XL2 = XP * (av + 1) * P1 + jo * (av * P1 + q1) + je * p1
                ZL2 = (XP + ZP + 1) * (av + 1) * P1 - 1 - XL2       # 2 (n_0 + 1) Pi = X' + Z' + 1
                return mt * (XL2 * (cv + 1) + ZL2 + cv + 1 - (0 if todd else 1) * cv)
            if nm == 'K3':
                if todd:
                    return cv * XL + ZP * (av + 1) * P + je * (av * P + q_) + jo * p_
                return cv * XL + 2 * (av + 1) * (n1 + 1) * ZP + je * 2 * av * (n1 + 1) + jo * 2 * n1 + cv - 2
            raise ValueError(nm)
        if name.startswith('Mix'):
            _, nu, de = name.split(':')
            lam = flint.fmpq(int(nu), int(de))
            B = lam * dom('Bj') + (1 - lam) * dom('K3')
        else:
            B = dom(name)
        self.B = B
        self.Wd = B - 1 + w
        self.subs = (av, cv, self.Wd, mt)
        sg = 1 if jodd == todd else -1
        self.sims = [(-sg * P1, -sg * p1, sg * q1), (-sg * P1, sg * q1, -sg * p1)]
        self.hn, self.hd = cv + 1, self.Wd - cv + 1               # theta_{L-1} = hn / hd exactly
        self.XP, self.ZP, self.Z = XP, ZP, self.ctx.from_dict({})
        self.tsodd = not jodd
        self.cache = {}
        import random
        rnd = random.Random(7)
        nv = len(self.VARS)
        self.pts = [(0,) * nv, (1,) * nv, (3,) * nv] + [tuple(rnd.choice((0, 1, 2, 5, 20)) for _ in range(nv)) for _ in range(5)]
        self.C4 = flint.fmpz_mpoly_ctx.get(('a', 'c', 'W', 'm', 'G', 'V1', 'V2'), 'lex')
        self.C4w = kind.get(('a', 'c', 'W', 'm'), 'lex')
        from collections import OrderedDict
        self.qcache, self.QMAX = OrderedDict(), 24
        self.RB = None

    def parts(self, f, sim):
        """theta is exact and there is no rho, so a linear function e = e00 + e01 theta is represented by the single
        polynomial hd e00 + hn e01 (stored under the key (0, 0)); every test and every bound is linear in e with
        coefficients free of theta, so the map commutes with the linear combinations of lin()"""
        # split by the theta degree and by the affine dependence on (G, V1, V2): Q = Q_1 + G Q_G + V1 Q_V1 + V2 Q_V2
        d = {}
        for mo, k in f.to_dict().items():
            if mo[8] > 0:
                raise ValueError('a top-tier U part depends on rho')
            gi = mo[4:7]
            if sum(gi) > 1:
                raise ValueError('a U part is not affine in (G, V)')
            g = 0 if sum(gi) == 0 else 1 + gi.index(1)
            d.setdefault((g, mo[7]), {})[mo[:4]] = int(k)
        C4 = self.C4w
        a_, c_, W_ = C4.gens()[:3]
        out = self.Z
        for g in range(4):
            P0, P1 = C4.from_dict(d.get((g, 0), {})), C4.from_dict(d.get((g, 1), {}))   # integer data, ctx may be rational
            Qpre = (W_ - c_ + 1) * P0 + (c_ + 1) * P1        # hd = W - n_L + 1, hn = n_L + 1 before the substitution
            if Qpre.is_zero():
                continue
            k2 = str(Qpre)                                    # bounded LRU cache of the compositions (exact keys)
            if k2 in self.qcache:
                self.qcache.move_to_end(k2)
            else:
                self.qcache[k2] = Qpre.compose(*self.subs, ctx=self.ctx)
                if len(self.qcache) > self.QMAX:
                    self.qcache.popitem(last=False)
            out = out + (self.qcache[k2] if g == 0 else self.sims[sim][g - 1] * self.qcache[k2])
        return {(0, 0): out}

    def nonneg(self, e):
        """hd e00 + hn e01 >= 0 (theta = hn/hd exactly), e in the collapsed form of parts()"""
        return self.pos(e.get((0, 0), self.Z))


CASCADE_TOP = ['Bj', 'BL1x', 'K3', 'Mix:3:4']

