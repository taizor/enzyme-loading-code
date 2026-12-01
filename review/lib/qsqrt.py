"""Exact arithmetic in Q(sqrt d) for a square-free integer d > 1, with an exact sign (no floating point)."""
from fractions import Fraction


class QS:
    __slots__ = ('a', 'b', 'd')

    def __init__(self, a, b=0, d=19):
        self.a, self.b, self.d = Fraction(a), Fraction(b), d

    def _c(self, o):
        if isinstance(o, QS):
            if o.d != self.d:
                raise ValueError('different fields')
            return o
        return QS(o, 0, self.d)

    def __add__(self, o):
        o = self._c(o); return QS(self.a + o.a, self.b + o.b, self.d)
    __radd__ = __add__

    def __neg__(self):
        return QS(-self.a, -self.b, self.d)

    def __sub__(self, o):
        return self + (-self._c(o))

    def __rsub__(self, o):
        return self._c(o) - self

    def __mul__(self, o):
        o = self._c(o)
        return QS(self.a * o.a + self.d * self.b * o.b, self.a * o.b + self.b * o.a, self.d)
    __rmul__ = __mul__

    def __pow__(self, n):
        r = QS(1, 0, self.d)
        for _ in range(n):
            r = r * self
        return r

    def sign(self):
        """sign of a + b sqrt d: by the signs of a and b, and a^2 against d b^2 when they differ"""
        sa = (self.a > 0) - (self.a < 0)
        sb = (self.b > 0) - (self.b < 0)
        if sb == 0:
            return sa
        if sa == 0 or sa == sb:
            return sb
        # opposite signs: |a| versus |b| sqrt d
        t = self.a * self.a - self.d * self.b * self.b
        return sa if t > 0 else (sb if t < 0 else 0)

    def __eq__(self, o):
        o = self._c(o); return self.a == o.a and self.b == o.b

    def __repr__(self):
        return f'{self.a} + {self.b}*sqrt({self.d})'


def eval_poly(coeffs, w):
    """sum_k coeffs[k] w^k for a list of integers or Fractions and w in Q(sqrt d) (Horner)"""
    r = QS(0, 0, w.d)
    for c in reversed(coeffs):
        r = r * w + c
    return r
