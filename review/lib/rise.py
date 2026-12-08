"""The rows right after a rise of an open prefix (Propositions S145, S147; v2.27). Variables (a, z, tau, p, w):
Z = Z_{j-1} = 1 + z, X = X_{j-1} = Z + 1 + a, n = n_j = 1 + p, e = e_{j-1} = (Z + 1) tau / (2 (1 + tau)) (so 0 <= e <= (Z + 1)/2),
W = X_j + 2 Z_j + 2 + w. Everything is multiplied by 2 T1, T1 = 1 + tau, to stay polynomial (python-flint)."""
import flint
import sympy as sp
import core_d as K

ctx = flint.fmpq_mpoly_ctx.get(('a', 'z', 'tau', 'p', 'w'), 'lex')
a, z, tau, p, w = ctx.gens()
one = ctx.from_dict({(0,) * 5: 1})
V = sp.symbols('f y1 y2 c D1 D2 pp Q1 Q2')      # level-1 left vector (f, f y, K row (c, D), P row (p, Q))


def nonneg(P):
    return all(c >= 0 for c in P.coeffs())


def setup(par):
    """par = parity of j - 1 (0 even, 1 odd); returns the polynomial quantities, each times 2 T1 where noted"""
    Z = 1 + z + 0 * one
    X = Z + 1 + a
    n = 1 + p
    jodd = (par == 0)
    Xj = (n + 1) * X + (n if jodd else 0)
    Zj = (n + 1) * Z + (0 if jodd else n)
    Wv = Xj + 2 * Zj + 2 + w
    T1 = 1 + tau
    two = 2 * T1                                  # the common factor
    E = (Z + 1) * tau                             # 2 T1 e
    Ah = two * (Wv - X) - E                       # 2 T1 A
    Rn = two * X + E                              # 2 T1 (X + e) ;  rho = Rn / Ah
    Xh = (n + 1) * (two * X + E) + two * n        # 2 T1 hat X'
    Dh = two * (Wv + 1) - Xh                      # 2 T1 D'
    Dg = two * (X + Z)                            # diagonal side, times 2 T1
    large = two * X
    small = two * (X - 1) + E
    s1p, s2p = (large, large) if par == 0 else (small, small)      # sides in +e_1, +e_2 (large for even j - 1)
    s1m, s2m = (small, small) if par == 0 else (large, large)
    verts = [(s1p, Dg - s1p), (s1p, s1p - Dg), (Dg - s2p, s2p), (s2p - Dg, s2p),
             (-s1m, Dg - s1m), (-s1m, s1m - Dg), (Dg - s2m, -s2m), (s2m - Dg, -s2m)]
    return dict(n=n, W=Wv, two=two, Ah=Ah, Rn=Rn, Xh=Xh, Dh=Dh, verts=verts, X=X, Z=Z, E=E)


def tofl(e, S):
    """a sympy polynomial in n, W -> flint (n, W of the setup)"""
    P = sp.Poly(sp.expand(e), K.n, K.W)
    r = 0 * one
    for (i, j), c in P.terms():
        r = r + flint.fmpq(int(sp.numer(c)), int(sp.denom(c))) * S['n'] ** i * S['W'] ** j
    return r


def linear(form):
    """coefficients of an affine form in the level-1 left vector: dict symbol -> sympy coefficient (in n, W)"""
    e = sp.expand(form)
    return {s: sp.expand(e.coeff(s)) for s in V}
