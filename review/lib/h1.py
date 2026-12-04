"""v2.13 (Proposition S59, hypothesis (H1) of Proposition S58): the threshold forms of Theorem 25 for a path given as a
list of segments, so that a path of every length is covered by finitely many symbolic layouts.

A segment is an explicit tier ('t', a) with n = 1 + a, or a generic block ('b', D, H, lam) of m >= 2 tiers, lam = m mod 2.
For a block B starting at absolute parity s, put d_B = A(s + 1, end) (the alternating suffix sum of B without its first
tier) and c_B = pr(B) - d_B. Fact 2 of the proof of Proposition S59, for every block of m >= 2 tiers: d_B >= 1 and
c_B - d_B >= 2 (one tier: d = 1, c - d = n - 1). The block is parametrized by D = d_B - 1 >= 0 and H = c_B - d_B - 2 >= 0,
i.e. d_B = 1 + D, pr(B) = 4 + 2D + H; this relaxes the set of
actual blocks (it forgets every other relation), so a coefficientwise test in (a, D, G) that passes for the relaxation
holds for every actual block.

Parity sums: E_p(r, K) = sum_{r <= j <= K, j = p mod 2} n_j pr(j + 1, K). Telescoping (n_j pr(j + 1, K) = pr(j, K) -
pr(j + 1, K)) gives E_0 + E_1 = pr(r, K) - 1 and, pairing the alternating sum, d_B = E_{s+1}(B) + lam. Concatenation:
E_p(B1 B2) = E_p(B1) pr(B2) + E_p(B2). These two rules are checked symbolically by verify_h1.py (SETUP).

The forms (Theorem 25 and its last forms, as stated in the paper; L = T - 1, pr(a, b) = prod_{a<=u<=b}(n_u + 1)):
  i <= L - 1: beta_i = n_i (c_i M_i (n_L + 2) + 2 d_i P_{i+1}) + sum_{i<j<=L-1} n_j (P_{j+1} if j = L - 1 (mod 2) else M_j),
              delta_i = (2 n_i Pi_i + 1) M_i - 1;  M_i = pr(i + 1, L - 1), P_k = pr(k, L), Pi_i = pr(0, i - 1),
              d_i = E_1(0, i - 1) + [i odd], c_i = Pi_i - d_i;
  odd T:  beta_L = n_0 pr(1, L) + n_L (2 e + 1) + sum_{even j in [2, L-2]} n_j pr(j + 1, L), e = E_1(0, L - 1),
          delta_L = E_0(0, L - 1);
  even T: beta_L = G h + n_L (2 e' + n_{L-1} + 2), h = n_L (n_{L-1} + 1) + 1, G = E_0(0, L - 2), e' = E_1(0, L - 1),
          delta_L = (2 n_L + 1) G + 2 n_L f' (n_{L-2} + 1), f' = 1 + E_1(0, L - 3);
          beta_{L+1} = n_0 n_1 P_2 + n_L (2 e'' + 1) + sum_{odd j in [3, L-2]} n_j P_{j+1}, e'' = n_1 pr(2, L - 1) + E_0(2, L - 1),
          delta_{L+1} = (n_{L-1} + 1)(n_0 n_1 pr(2, L - 2) + E_1(3, L - 2)).
"""
import sympy as sp


class Path:
    def __init__(self, segs):
        self.segs = list(segs)
        self.start = []                     # absolute parity of the first tier of each segment
        par = 0
        for s in self.segs:
            self.start.append(par)
            par = (par + (1 if s[0] == 't' else s[3])) % 2
        self.lenpar = par                   # T mod 2

    # ---------------------------------------------------------------- segment data
    def seg_pr(self, k):
        s = self.segs[k]
        if s[0] == 't':
            return 2 + s[1]
        return 4 + 2 * s[1] + s[2]

    def seg_E(self, k):
        s, sg = self.segs[k], self.start[k]
        if s[0] == 't':
            E = [0, 0]; E[sg] = 1 + s[1]
            return E
        d = 1 + s[1]
        E = [0, 0]
        E[(sg + 1) % 2] = d - s[3]
        E[sg] = self.seg_pr(k) - 1 - E[(sg + 1) % 2]
        return E

    def pr(self, a, b):
        """product over the segments a..b (inclusive), 1 if empty"""
        r = sp.Integer(1)
        for k in range(a, b + 1):
            r *= self.seg_pr(k)
        return r

    def E(self, p, a, b):
        e = sp.Integer(0)
        for k in range(a, b + 1):
            e = e * self.seg_pr(k) + self.seg_E(k)[p]
        return e

    # ---------------------------------------------------------------- explicit tiers
    def n(self, k):
        s = self.segs[k]
        assert s[0] == 't', 'an explicit tier is needed here'
        return 1 + s[1]

    def par(self, k):
        return self.start[k]

    @property
    def K(self):
        return len(self.segs)

    # ---------------------------------------------------------------- forms
    def d(self, i):                     # d_i for the explicit tier i (prefix = segments 0..i-1)
        lp = sum((1 if s[0] == 't' else s[3]) for s in self.segs[:i]) % 2
        return self.E(1, 0, i - 1) + lp

    def internal(self, i):
        """(beta_i, delta_i) for the explicit tier at segment i, i <= L - 1 (i not the last segment)"""
        Lk = self.K - 1
        assert self.segs[Lk][0] == 't' and i < Lk
        ni, nL = self.n(i), self.n(Lk)
        Pi = self.pr(0, i - 1)
        d = self.d(i)
        c = Pi - d
        M = self.pr(i + 1, Lk - 1)
        P1 = self.pr(i + 1, Lk)
        pL1 = (self.par(Lk) + 1) % 2                     # parity of L - 1 (absolute)
        S = self.E(pL1, i + 1, Lk - 1) * (nL + 1) + self.E(self.par(Lk), i + 1, Lk - 1)
        beta = ni * (c * M * (nL + 2) + 2 * d * P1) + S
        delta = (2 * ni * Pi + 1) * M - 1
        return sp.expand(beta), sp.expand(delta)

    def last_odd(self):
        """T odd: needs explicit tiers 0, 1 and the last one"""
        Lk = self.K - 1
        assert self.lenpar == 1
        n0, nL = self.n(0), self.n(Lk)
        e = self.E(1, 0, Lk - 1)
        beta = n0 * self.pr(1, Lk) + nL * (2 * e + 1) + self.E(0, 2, Lk - 1) * (nL + 1)
        delta = self.E(0, 0, Lk - 1)
        return sp.expand(beta), sp.expand(delta)

    def last_even(self):
        """T even, main form: needs explicit tiers L - 2, L - 1, L (and L - 3 for f')"""
        Lk = self.K - 1
        assert self.lenpar == 0
        nL, N, m = self.n(Lk), self.n(Lk - 1), self.n(Lk - 2)
        G = self.E(0, 0, Lk - 2)
        e1 = self.E(1, 0, Lk - 1)
        h = nL * (N + 1) + 1
        f1 = 1 + self.E(1, 0, Lk - 3)
        beta = G * h + nL * (2 * e1 + N + 2)
        delta = (2 * nL + 1) * G + 2 * nL * f1 * (m + 1)
        return sp.expand(beta), sp.expand(delta)

    def extra_even(self):
        """T even, extra form: needs explicit tiers 0, 1, 2 and L - 2, L - 1, L"""
        Lk = self.K - 1
        assert self.lenpar == 0
        n0, n1, nL, N = self.n(0), self.n(1), self.n(Lk), self.n(Lk - 1)
        e2 = n1 * self.pr(2, Lk - 1) + self.E(0, 2, Lk - 1)
        beta = n0 * n1 * self.pr(2, Lk) + nL * (2 * e2 + 1) + self.E(1, 3, Lk - 1) * (nL + 1)
        delta = (N + 1) * (n0 * n1 * self.pr(2, Lk - 2) + self.E(1, 3, Lk - 2))
        return sp.expand(beta), sp.expand(delta)

    def forms(self):
        """{index: (beta, delta)} for the explicit internal tiers and the last forms ('L', 'L+1')"""
        out = {}
        for k in range(self.K - 1):
            if self.segs[k][0] == 't':
                out[k] = self.internal(k)
        if self.lenpar == 1:
            out['L'] = self.last_odd()
        else:
            out['L'] = self.last_even()
            out['L+1'] = self.extra_even()
        return out


def nonneg(e, syms):
    """e has nonnegative coefficients as a polynomial in syms (all >= 0)"""
    e = sp.expand(e)
    if e == 0:
        return True
    return all(c >= 0 for c in sp.Poly(e, *syms).coeffs())
