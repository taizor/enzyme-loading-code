"""v2.9 (3B): nonnegativity of a bilinear function on a strip, by four coefficient conditions.

Lemma. Let F(theta, rho) = A + B theta + C rho + D theta rho with 0 <= theta <= h and rho >= r >= 0. Then F >= 0 on the
whole set if and only if
    C >= 0,   C + D h >= 0,   A + C r >= 0,   A + B h + (C + D h) r >= 0.
Proof. For fixed theta, F is affine in rho with slope C + D theta, a convex combination of C and C + D h, so >= 0, and the
minimum over rho >= r is at rho = r (and the conditions are necessary: rho -> infinity at theta = 0, h). F(theta, r) is
affine in theta, so its minimum over [0, h] is at an endpoint. QED
Corollary (monotone lower bound). If the first two conditions hold, the last two at a lower bound lo <= r imply them at r
(both are nondecreasing in r). So any certified lo with 0 <= lo <= r may be used.

Here h = hn / hd with hd > 0 on the domain; all conditions are multiplied by hd. Positivity of a polynomial is certified by
nonnegative coefficients in the domain variables (all >= 0). Exact (python-flint fmpz_mpoly)."""


def pos(q):
    return q.is_zero() or all(v >= 0 for v in q.coeffs())


def bilinear_ok(A, B, C, D, hn, hd, lows):
    """lows: candidate lower bounds lo for rho (each certified 0 <= lo <= r on the domain), in the order tried; None for
    lo = 0. Returns the index of the first lo that certifies F >= 0, or -1."""
    if not pos(C):
        return -1
    r1 = hd * C + hn * D                       # hd (C + D h)
    if not pos(r1):
        return -1
    c0 = hd * A + hn * B                       # hd (A + B h)
    for i, lo in enumerate(lows):
        if lo is None:
            if pos(A) and pos(c0):
                return i
        elif pos(A + C * lo) and pos(c0 + r1 * lo):
            return i
    return -1
