"""v2.11 (P145_c2 / Proposition S123 (C2)): the exact test of the top-tier K rows. theta_{L-1} = hn/hd exactly and no rho,
so a case coef0 d1 - s1 coef1 c - s2 coef2 d2 = A + B theta >= 0 is the polynomial test hd A + hn B >= 0 (hd >= 1 on the
region). Built on lib/c23.Tester (the split of a row into its (G, V) pieces and the cached compositions)."""
import c23
import core_t


class TesterTop(c23.Tester):
    def __init__(self, mode):
        self.D = core_t.domain_top(mode)
        self.C2 = self.D['ctx']
        self.Z = self.C2.from_dict({})
        self.C4 = c23.flint.fmpz_mpoly_ctx.get(('a', 'c', 'W', 'm'), 'lex')
        self.cache = {}

    def row(self, r, only=None):
        """r = (c, d1, d2). Returns {(sim index, s1, s2): 0 (passes) or -1}"""
        Z, hn, hd = self.Z, self.D['hn'], self.D['hd']
        parts = [self.split(r[1]), self.split(r[0]), self.split(r[2])]
        res = {}
        for si, sim in enumerate(self.D['sims']):
            Ls = []
            for P_, cf in zip(parts, self.D['coef']):
                T = {}
                for (g, t, rr), p in P_.items():
                    if rr:
                        raise ValueError('a top-tier row depends on rho')
                    T[t] = T.get(t, Z) + (p if g == 0 else sim[g - 1] * p)
                Ls.append(cf * (hd * T.get(0, Z) + hn * T.get(1, Z)))
            for s1 in (1, -1):
                for s2 in (1, -1):
                    res[(si, s1, s2)] = 0 if self.pos(Ls[0] - s1 * Ls[1] - s2 * Ls[2]) else -1
        return res
