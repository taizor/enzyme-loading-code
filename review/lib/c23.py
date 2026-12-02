"""v2.9: the exact coefficient tests of (C2) for the kind-(d) K rows on one region (Propositions S109, S121), with the
bilinear-strip lemma of lib/bilinear.py. A K row (c, d1, d2) is tested, for each of the 8 similarities of Lemma S108 and
the 4 signs of the absolute values, by
    coef0 * d1 - s1 * coef1 * c - s2 * coef2 * d2 = A + B theta + C rho + D theta rho >= 0,  0 <= theta <= hn/hd, rho >= RBm
(coefficients from core_d.domain). The P rows are covered by the mirror (verify: core_d.mirror_row).
Each case returns the index of the lower bound for rho that certifies it (0: lo = 0, 1: lo = 1, 2: Dn, 3: RBm), or -1."""
import flint
import core_d as K


class Tester:
    def __init__(self, mode):
        self.D = K.domain(mode)
        self.C2 = self.D['ctx']
        self.Z = self.C2.from_dict({})
        self.C4 = flint.fmpz_mpoly_ctx.get(('a', 'c', 'W', 'm'), 'lex')
        self.cache = {}

    def split(self, f):
        """flint poly in (a, c, W, m, G, V1, V2, T1, R1) -> {(g, t, r): poly in the region's variables};
        g = 0, 1, 2, 3 for 1, G, V1, V2 (each entry is affine in (G, V1, V2) and in T1, R1 separately: checked)"""
        parts = {}
        for mo, k in f.to_dict().items():
            gi = mo[4:7]
            if sum(gi) > 1 or mo[7] > 1 or mo[8] > 1:
                raise ValueError('a row is not affine in (G, V) or not bilinear in (T1, R1)')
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

    def row(self, r, only=None):
        """r = (c, d1, d2). Returns {(sim index, s1, s2): lo index}; with only = {case: lo}, checks exactly that lo"""
        Z, hn, hd, lows = self.Z, self.D['hn'], self.D['hd'], self.D['lows']
        parts = [self.split(r[1]), self.split(r[0]), self.split(r[2])]
        res = {}
        for si, sim in enumerate(self.D['sims']):
            Ls = []
            for P_, cf in zip(parts, self.D['coef']):
                T = {}
                for (g, t, rr), p in P_.items():
                    T[(t, rr)] = T.get((t, rr), Z) + (p if g == 0 else sim[g - 1] * p)
                g_ = lambda k: cf * T.get(k, Z)
                A0, B0, C0, D0 = g_((0, 0)), g_((1, 0)), g_((0, 1)), g_((1, 1))
                Ls.append((A0, C0, hd * A0 + hn * B0, hd * C0 + hn * D0))
            for s1 in (1, -1):
                for s2 in (1, -1):
                    A_, C_, c0, r1 = [Ls[0][i] - s1 * Ls[1][i] - s2 * Ls[2][i] for i in range(4)]
                    ok = -1
                    if self.pos(C_) and self.pos(r1):
                        cand = range(len(lows)) if only is None else [only[(si, s1, s2)]]
                        for li in cand:
                            lo = lows[li]
                            if (lo is None and self.pos(A_) and self.pos(c0)) or \
                               (lo is not None and self.pos(A_ + C_ * lo) and self.pos(c0 + r1 * lo)):
                                ok = li
                                break
                    res[(si, s1, s2)] = ok
        return res
