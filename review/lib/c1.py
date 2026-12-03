"""v2.10 (P144 / Proposition S122): the (C1) test for the U parts of the kind-(d) core tails (lib/core_d.py), independent
of code/.

(C1) at the cut t = j - 1 (Lemma S78): s_f - h_t(d) >= 0 with d = -s_U, h_t the support function of the U ratios
(Lemma S64). h_t is replaced by the sided bounds (Lemma S68, Proposition S92 step 2), with the prefix chain
X_t = X' = (n_0 + 1) Pi + S_0, Z_t = Z' = n_0 Pi + S_1, Pi = 1 + S_0 + S_1 (S_0, S_1 >= 0; notes/DOMAIN_LEMMA.md step 2):
  * mixed signs (an axis direction counts as mixed), M = max |d_i|, m = min |d_i|: X M + Z m on the larger side, (X - 1) M +
    (Z + 1) m on the smaller side; the larger side is the one whose positive component has the larger modulus when t is
    even, the other one when t is odd;
  * both components of one sign: X M on the larger side (+ for even t, - for odd t), (X - 1) M on the smaller side;
  * d = 0: 0.
Signs and orders are decided by the strip test below; an undecided sign or order is split into hypotheses, each with the
bound valid where it holds, and every bound must pass on the whole region (then at every point the matching bound holds).

The word above tier j + 1 (tiers j + 2..L - 1, at least two) has similarity (-sigma P'', V), V = (sigma e1, -sigma q) or
(-sigma q, sigma e1), on the family P'' = 4 + 2E + F, e1 = 1 + E, q = P'' - 1 - e1 (E, F >= 0), which contains every size
(Proposition S114); sigma = +1 when j and T have the same parity, -1 otherwise. theta_{j+1} <= P''/(W - P'' + 2),
rho_{j+1} >= (W - P'' + 2)^2. Variables of a region: A, N1, E, F, C, N0, S0, S1, w >= 0 (n_j = 1 + A, n_{j+1} = 1 + N1,
n_L = 1 + C, n_0 = 1 + N0). Strip test: lib/bilinear.py with the lower bounds 0, hd = W - P'' + 2 and hd^2 for rho (1 <= hd on the region)."""
import flint
import core_d as K

VARS = ('A', 'N1', 'E', 'F', 'C', 'N0', 'S0', 'S1', 'w')


class Region:
    def __init__(self, name, jodd, todd, rational=False):
        self.name, self.jodd, self.todd = name, jodd, todd
        kind = flint.fmpq_mpoly_ctx if rational else flint.fmpz_mpoly_ctx
        self.ctx = kind.get(VARS, 'lex')
        A_, N1, E_, F_, C_, N0, S0, S1, w = self.ctx.gens()
        one = self.ctx.from_dict({(0,) * 9: 1})
        n1, av, cv, n0 = 1 + N1, 1 + A_, 1 + C_, 1 + N0
        PPP = 4 + 2 * E_ + F_; e1 = 1 + E_; P = (n1 + 1) * PPP
        p_ = n1 * PPP + e1; q_ = PPP - 1 - e1                  # the whole word on tiers j+1..L-1: p + q = P - 1
        Pi0 = 1 + S0 + S1; XP = (n0 + 1) * Pi0 + S0; ZP = n0 * Pi0 + S1
        jo, je = (1, 0) if jodd else (0, 1)
        XL = XP * (av + 1) * P + jo * (av * P + q_) + je * p_     # X_{L-1} (Proposition S114, identity 1)

        def dom(nm):
            if nm == 'Bj':          # beta_j: the rule form of tier j with its exact suffix (sum of beta_j)
                suf = (cv + 1) * p_ + q_ if jodd != todd else p_ + (cv + 1) * q_
                return av * P * (XP * (cv + 1) + ZP + cv + 1 - je * cv) + suf
            if nm == 'Bj1x':        # beta_{j+1} (notes/DOMAIN_LEMMA.md)
                Xj = (av + 1) * XP + jo * av; Zj = (av + 1) * ZP + je * av
                suf = (cv + 1) * q_ + e1 if (not jodd) != todd else q_ + (cv + 1) * e1
                return n1 * PPP * (Xj * (cv + 1) + Zj + cv + 1 - jo * cv) + suf
            if nm == 'K3':
                if todd:            # beta_L of the last form (Lemma S112, Proposition S114 identity 2)
                    return cv * XL + ZP * (av + 1) * P + je * (av * P + q_) + jo * p_
                return cv * XL + 2 * (av + 1) * (n1 + 1) * ZP + je * 2 * av * (n1 + 1) + jo * 2 * n1 + cv - 2   # <= beta - 1
            raise ValueError(nm)
        if name.startswith('Mix'):  # Mix:3:4 = (3 Bj + K3)/4
            _, nu, de = name.split(':')
            lam = flint.fmpq(int(nu), int(de))
            B = lam * dom('Bj') + (1 - lam) * dom('K3')
        else:
            B = dom(name)
        self.B = B
        self.Wd = B - 1 + w
        self.subs = (av, cv, self.Wd, n1)
        sg = 1 if jodd == todd else -1
        self.sims = [(-sg * PPP, sg * e1, -sg * q_), (-sg * PPP, -sg * q_, sg * e1)]
        self.hn, self.hd = PPP, self.Wd - PPP + 2                 # theta <= hn / hd
        self.RB = self.hd * self.hd
        self.XP, self.ZP, self.Z = XP, ZP, self.ctx.from_dict({})
        self.tsodd = not jodd                                     # t = j - 1 odd  <=>  j even
        self.cache = {}
        import random
        rnd = random.Random(7)
        self.pts = [(0,) * 9, (1,) * 9, (3,) * 9] + [tuple(rnd.choice((0, 1, 2, 5, 20)) for _ in range(9)) for _ in range(5)]
        self.C4 = flint.fmpz_mpoly_ctx.get(('a', 'c', 'W', 'm', 'G', 'V1', 'V2'), 'lex')

    # ---- polynomials as dicts {(t, r): poly} (bilinear in theta, rho)
    def parts(self, f, sim):
        out = {}
        d = {}
        for mo, k in f.to_dict().items():
            d.setdefault((mo[7], mo[8]), {})[mo[:7]] = int(k)
        for key, dd in d.items():
            kk = (tuple(sorted(dd.items())), sim)
            if kk not in self.cache:
                self.cache[kk] = self.C4.from_dict(dd).compose(*self.subs, *self.sims[sim], ctx=self.ctx)
            out[key] = self.cache[kk]
        return out

    @staticmethod
    def pos(q):
        return q.is_zero() or min(q.coeffs()) >= 0

    def lin(self, *terms):
        out = {}
        for c, d in terms:
            for k, v in d.items():
                out[k] = out.get(k, self.Z) + c * v
        return out

    def falsified(self, A, B, C, D):
        """exact evaluation at sample points of the region (theta = 0 or hn/hd, rho = hd^2): a negative value shows that
        e >= 0 fails there, so no coefficient test can pass (a shortcut that never certifies anything)"""
        from fractions import Fraction
        for x in self.pts:
            hd = self._ev(self.hd, x)
            if hd <= 0:
                continue
            rb = hd * hd
            a, b, c, d = (self._ev(q, x) for q in (A, B, C, D))
            for th in (Fraction(0), Fraction(self._ev(self.hn, x), hd)):
                if a + b * th + (c + d * th) * rb < 0:
                    return True
        return False

    @staticmethod
    def _ev(q, x):
        from fractions import Fraction
        if q.is_zero():
            return 0
        v = q(*x)
        return int(v) if isinstance(v, flint.fmpz) else Fraction(int(v.p), int(v.q))

    def nonneg(self, e):
        """e >= 0 for 0 <= theta <= hn/hd, rho >= (hd)^2 (bilinear strip lemma; lower bounds 0, then hd^2)"""
        Z = self.Z
        A, B, C, D = (e.get(k, Z) for k in ((0, 0), (1, 0), (0, 1), (1, 1)))
        if self.pos(A) and self.pos(B) and self.pos(C) and self.pos(D):
            return True                        # every term >= 0 (theta, rho >= 0)
        if self.falsified(A, B, C, D):
            return False
        if not self.pos(C):
            return False
        r1 = self.hd * C + self.hn * D
        if not self.pos(r1):
            return False
        c0 = self.hd * A + self.hn * B
        if self.pos(A) and self.pos(c0):
            return True
        for lo in (self.hd, self.RB):          # 1 <= hd <= hd^2 <= rho (region fact)
            if self.pos(A + C * lo) and self.pos(c0 + r1 * lo):
                return True
        return False

    def sgn(self, d):
        if all(v.is_zero() for v in d.values()):
            return 0
        if self.nonneg(d):
            return 1
        if self.nonneg(self.lin((-1, d))):
            return -1
        return None

    def bounds(self, d1, d2, g1, g2):
        """the sided bounds of h_t(d) under the sign hypothesis (g1, g2) (each in {-1, 0, 1})"""
        XP, ZP = self.XP, self.ZP
        if g1 == 0 and g2 == 0:
            return [{}]
        if g1 * g2 <= 0:                       # mixed or axis
            pc, nc = (d1, self.lin((-1, d2))) if (g1 >= 0 and g2 <= 0) else (d2, self.lin((-1, d1)))
            o = self.sgn(self.lin((1, pc), (-1, nc)))
            orders = [True, False] if o is None else [o >= 0]
            out = []
            for poslarger in orders:
                Mx, mn = (pc, nc) if poslarger else (nc, pc)
                larger = poslarger != self.tsodd
                out.append(self.lin((XP, Mx), (ZP, mn)) if larger else self.lin((XP - 1, Mx), (ZP + 1, mn)))
            return out
        plus = g1 > 0
        larger = plus != self.tsodd
        a1, a2 = (d1, d2) if plus else (self.lin((-1, d1)), self.lin((-1, d2)))
        k = XP if larger else XP - 1
        o = self.sgn(self.lin((1, a1), (-1, a2)))
        if o is None:
            return [self.lin((k, a1)), self.lin((k, a2))]
        return [self.lin((k, a1 if o >= 0 else a2))]

    def case(self, U, sim):
        """True if the U part (f, u1, u2) satisfies (C1) at this similarity on the whole region"""
        f, u1, u2 = (self.parts(x, sim) for x in U)
        d1, d2 = self.lin((-1, u1)), self.lin((-1, u2))
        g1, g2 = self.sgn(d1), self.sgn(d2)
        hyps = [(x, y) for x in ([g1] if g1 is not None else [1, -1]) for y in ([g2] if g2 is not None else [1, -1])]
        for h in hyps:
            for b in self.bounds(d1, d2, *h):
                if not self.nonneg(self.lin((1, f), (-1, b))):
                    return False
        return True


CLASSES = [('odd', 'odd'), ('odd', 'even'), ('even', 'odd'), ('even', 'even')]   # (j parity, T parity)
CASCADE = ['Bj', 'Bj1x', 'K3', 'Mix:3:4']


def u_parts(tl):
    """distinct U parts (f, u1, u2) with u1 or u2 nonzero, as flint triples sorted by their string form"""
    U = {}
    for gl, rid, t in tl:
        r = t[0:3]
        if r[1] != 0 or r[2] != 0:
            f = tuple(K.to_flint(e) for e in r)
            U.setdefault(tuple(str(x) for x in f), f)
    return [U[k] for k in sorted(U)]


def mirror_u(u):
    """Lemma S72 on a U part: (f, u1, u2) -> (f, u2, u1) with V1 <-> V2"""
    C = K.ctx9(); g = C.gens()
    sw = (g[0], g[1], g[2], g[3], g[4], g[6], g[5], g[7], g[8])
    f, u1, u2 = (x.compose(*sw, ctx=C) for x in u)
    return (f, u2, u1)


def representatives(Ul):
    """indices of one U part of each mirror pair (the first in the sorted order) and the map index -> partner index"""
    from exact import check
    key = {tuple(str(x) for x in u): i for i, u in enumerate(Ul)}
    mk = [tuple(str(x) for x in mirror_u(u)) for u in Ul]
    check(all(k in key for k in mk), 'the U parts are closed under the mirror of Lemma S72')
    partner = [key[k] for k in mk]
    reps = [i for i in range(len(Ul)) if i <= partner[i]]
    return reps, partner
