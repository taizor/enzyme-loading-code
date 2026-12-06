"""(C1) for the U parts of the words rising at L - 2 (cut t = L - 3): region, forms, sided pieces (notes/U_PARTS.md).

Region variables (all >= 0): a = 1 + A = n_{L-2}, b = 1 + B = n_{L-1}, c = 1 + C = n_L, n_0 = 1 + N0 (first letter),
S0 = sum_{odd j <= T} n_j Pi_{j+1..T}, S1 = sum_{even 1 <= j <= T} n_j Pi_{j+1..T} (T = L - 3), Pi = Pi_{1..T} = 1 + S0 + S1,
Pi' = Pi_{0..T} = (n_0 + 1) Pi, X' = X_T = Pi' + S0, Z' = Z_T = n_0 Pi + S1, and z = W + 1 = beta_{L-1} + w, w >= 0.
"""
import itertools
import flint
import sympy as sp

V = ('A', 'B', 'C', 'N0', 'S0', 'S1', 'w')
ctx = flint.fmpq_mpoly_ctx.get(V, 'lex')
A, B, C, N0, S0, S1, w = ctx.gens()
one = ctx.from_dict({(0,) * 7: 1})
MONS = [one, A, B, C, N0, S0, S1, w]
MON_NAMES = ['1', 'A', 'B', 'C', 'N0', 'S0', 'S1', 'w']
a, b, c = sp.symbols('a b c', positive=True)


def nonneg(p):
    return p.is_zero() or min(x for x in p.coeffs()) >= 0


def subdomains():
    """index 0: the base domain; 1..27: a, b, c in {1, 2, >= 3} (integers)"""
    out = [('base', 1 + A, 1 + B, 1 + C)]
    for va, vb, vc in itertools.product((1, 2, None), repeat=3):
        out.append((f'a={va or ">=3"},b={vb or ">=3"},c={vc or ">=3"}',
                    one * va if va else 3 + A, one * vb if vb else 3 + B, one * vc if vc else 3 + C))
    return out


def forms(fa, fb, fc, todd):
    """rule forms beta_{L-1}, beta_{L-2}, beta_0, the last form (beta_L, beta_L - delta_L) of the cut parity, and the
    constraints G >= 0 valid for W >= W* (Theorem 25 forms, S113-WSTAR): Q_{L-1}, Q_L and z - beta_k, w (z - beta_k),
    z (z - beta_k) for k = L - 2, 0, L."""
    n0 = 1 + N0
    Pi = 1 + S0 + S1
    Pp = (n0 + 1) * Pi
    Xp = Pp + S0
    Zp = n0 * Pi + S1
    d1 = (fa + 1) * S0 + (1 if todd else fa)                          # d_{L-1} = E_{L-2} + [L - 2 even]
    bL1 = fb * ((fa + 1) * Pp * (fc + 2) + fc * d1)
    dL1 = 2 * fb * (fa + 1) * Pp + 0                                    # delta_{L-1} = (2 n_{L-1} Pi_{L-2} + 1) M - 1, M = 1
    d2 = S0 + (0 if todd else 1)                                        # d_{L-2} = E_{L-3} + [L - 3 even]
    bL2 = fa * ((Pp - d2) * (fb + 1) * (fc + 2) + 2 * d2 * (fb + 1) * (fc + 1)) + fb * (fc + 1)
    Spar, Soth = (S0, S1) if todd else (S1, S0)
    b0 = n0 * Pi * (fa + 1) * (fb + 1) * (fc + 2) + (fa + 1) * (fb + 1) * ((fc + 1) * Spar + Soth) + fa * (fb + 1) + fb * (fc + 1)
    if todd:
        e = (fb + 1) * (fa + 1) * S0 + fb
        bL = (fc + 1) * (fb + 1) * ((fa + 1) * Zp + fa) + fc * (2 * e + 1)
        bmd = bL - (fb + 1) * ((fa + 1) * Zp + fa)
    else:
        X = (fa + 1) * Xp + fa
        Z = (fa + 1) * Zp
        bL = fc * (fb + 1) * X + Z + fc
        bmd = Z * fc * (fb - 1) + 2 * fb * fc * (X - (fa + 1) * Pp) + fb * fc
    z = bL1 + w
    G = [z * z - bL1 * (z + 1) + dL1, z * z - bL * z - bmd]
    names = ['Q_{L-1}', 'Q_L']
    for nm, be in (('L-2', bL2), ('0', b0), ('L', bL)):
        G += [z - be, w * (z - be), z * (z - be)]
        names += [f'z-b{nm}', f'w(z-b{nm})', f'z(z-b{nm})']
    return dict(n0=n0, Pi=Pi, Pp=Pp, Xp=Xp, Zp=Zp, z=z, fW=z - 1, G=G, Gnames=names,
                beta={'L-1': bL1, 'L-2': bL2, '0': b0, 'L': bL}, bmd=bmd, dL1=dL1)


def crude_z(fa, fb, fc):
    """beta_{L-1} with d_{L-1} >= (a + 1) S0 + 1 (both parities): the domain of the crude test"""
    n0 = 1 + N0
    Pi = 1 + S0 + S1
    Pp = (n0 + 1) * Pi
    return fb * ((fa + 1) * Pp * (fc + 2) + fc * ((fa + 1) * S0 + 1)) + w, Pp + S0


def tofl(e, fa, fb, fc, fW):
    P = sp.Poly(sp.expand(e), a, b, c, sp.Symbol('W'))
    r = 0 * one
    for mon, co in P.terms():
        t = one * flint.fmpq(int(sp.numer(co)), int(sp.denom(co)))
        for base, k in zip((fa, fb, fc, fW), mon):
            if k:
                t = t * base ** k
        r = r + t
    return r


def absp(p):
    return p if p.is_zero() else ctx.from_dict({m: abs(x) for m, x in zip(p.monoms(), p.coeffs())})


def pieces(d1, d2, Xp, Zp, Pp, par):
    """the 8 closed pieces (sign of d_1, sign of d_2, which modulus is larger) with the bound of h_T on each and the
    piece constraints (each >= 0 on the piece): PREM-SIDED for mixed signs; for one sign, sublinearity
    h(d) <= (M - m) h(+-e_big) + m h(+-(1, 1)) with h(+-e) <= X (larger side) or X - 1 (smaller side) (PREM-SIDED at m = 0)
    and h_T(+-(1, 1)) <= Pi_T - 1 (DIAG lemma)."""
    out = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            m1, m2 = s1 * d1, s2 * d2
            for big in (0, 1):
                M, m = (m1, m2) if big == 0 else (m2, m1)
                if s1 * s2 < 0:
                    cb = s1 if big == 0 else s2
                    larger = (cb > 0) if par == 0 else not (cb > 0)
                    bnd = Xp * M + Zp * m if larger else (Xp - 1) * M + (Zp + 1) * m
                else:
                    larger = (s1 > 0) if par == 0 else not (s1 > 0)
                    bnd = (M - m) * (Xp if larger else Xp - 1) + m * (Pp - 1)
                out.append((f'{"+" if s1 > 0 else "-"}{"+" if s2 > 0 else "-"}{big}', bnd, [m1, m2, M - m]))
    return out


def generators(G, pc):
    return [g * mo for g in list(G) + list(pc) for mo in MONS]


def check_mult(F, gens, mult):
    """mult: list of (k, num, den) with num/den >= 0; True iff F - sum q_k gens_k has nonnegative coefficients"""
    R = F
    for k, nu, de in mult:
        if nu < 0 or de <= 0:
            return False
        R = R - flint.fmpq(nu, de) * gens[k]
    return nonneg(R)
