"""Dead words of the coupled tails (Proposition S92) at the cut T = L - 3, by the stop tier tau (notes/COUPLED.md).

tau = 0 (the first letter is the stop): the region of lib/uparts.py, chain Lambda = Pi_{1..T} = 1 + S0 + S1.
tau >= 1: region variables (all >= 0) A, B, C (a, b, c = n_{L-2}, n_{L-1}, n_L), N0 (n_0 = 1 + N0), R0, R1 (the parity sums of
tiers 1..tau-1: R0 over odd j, R1 over even j, so Pi_{1..tau-1} = 1 + R0 + R1, X_{tau-1} = Pi_{tau-1} + R0), V (n_tau = 1 + V),
E1, E2 (the segment tiers tau+1..T: E1 = sum over j = T mod 2 of n_j pr(j+1, T), E2 over the other j, Lambda = pr(tau+1, T)
= 1 + E1 + E2) and w (z = beta_{L-1} + w).
"""
import flint
import uparts as U

V2 = ('A', 'B', 'C', 'N0', 'R0', 'R1', 'V', 'E1', 'E2', 'w')
ctx2 = flint.fmpq_mpoly_ctx.get(V2, 'lex')
A2, B2, C2, N02, R0, R1, V, E1, E2, w2 = ctx2.gens()
one2 = ctx2.from_dict({(0,) * 10: 1})
MONS2 = [one2, A2, B2, C2, N02, R0, R1, V, E1, E2, w2]


def cut_forms(fa, fb, fc, todd, n0, Pi, S0, S1, w, one):
    """the forms of lib/uparts.forms with n_0, Pi = Pi_{1..T}, S0, S1, w given as polynomials"""
    Pp = (n0 + 1) * Pi
    Xp = Pp + S0
    Zp = n0 * Pi + S1
    d1 = (fa + 1) * S0 + (1 if todd else fa)
    bL1 = fb * ((fa + 1) * Pp * (fc + 2) + fc * d1)
    dL1 = 2 * fb * (fa + 1) * Pp
    d2 = S0 + (0 if todd else 1)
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
    return dict(Pp=Pp, Xp=Xp, Zp=Zp, z=z, fW=z - 1, G=G, Gnames=names, beta={'L-1': bL1, 'L-2': bL2, '0': b0, 'L': bL}, bmd=bmd, dL1=dL1)


def tau_forms(fa, fb, fc, todd, tauodd):
    """tau >= 1: the cut forms in the tau variables, the rule form (beta_tau, delta_tau) and its constraints"""
    n0 = 1 + N02
    Ppre = 1 + R0 + R1
    Pim1 = (n0 + 1) * Ppre                                   # Pi_{tau-1} = pr(0, tau-1)
    Xm1 = Pim1 + R0                                          # X_{tau-1}
    nu = 1 + V
    Lam = 1 + E1 + E2
    Eodd, Eeven = (E1, E2) if todd else (E2, E1)            # segment sums over odd / even j
    S0 = R0 * (nu + 1) * Lam + (nu * Lam if tauodd else 0) + Eodd
    S1 = R1 * (nu + 1) * Lam + (0 if tauodd else nu * Lam) + Eeven
    Pi = Ppre * (nu + 1) * Lam
    f = cut_forms(fa, fb, fc, todd, n0, Pi, S0, S1, w2, one2)
    dt = R0 + (1 if tauodd else 0)                           # d_tau = S0_{tau-1} + [tau - 1 even]
    bt = nu * ((Pim1 - dt) * Lam * (fa + 1) * (fb + 1) * (fc + 2) + 2 * dt * Lam * (fa + 1) * (fb + 1) * (fc + 1)) \
        + (fa + 1) * (fb + 1) * ((fc + 1) * E1 + E2) + fa * (fb + 1) + fb * (fc + 1)
    dlt = (2 * nu * Pim1 + 1) * Lam * (fa + 1) * (fb + 1) - 1
    z = f['z']
    f['G'] = f['G'] + [z * z - bt * (z + 1) + dlt, z - bt, w2 * (z - bt), z * (z - bt)]
    f['Gnames'] = f['Gnames'] + ['Q_tau', 'z-btau', 'w(z-btau)', 'z(z-btau)']
    f.update(Pim1=Pim1, Xm1=Xm1, nu=nu, Lam=Lam, S0=S0, S1=S1, Pi=Pi, btau=bt, dtau=dlt, n0=n0)
    return f


def stops(M, m, Xm1, Pim1, tauodd):
    """upper bounds of the two stop terms n_tau (h_{tau-1}(w) + M), n_tau (h_{tau-1}(-w) - m) without the factor n_tau:
    same-sign bounds h_{tau-1}(+-w) <= (M - m) X_side + m (Pi_{tau-1} - 1), larger side = +w at even tau - 1"""
    even_prev = bool(tauodd)                                 # tau - 1 even  <=>  tau odd
    Xw = Xm1 if even_prev else Xm1 - 1
    Xmw = Xm1 - 1 if even_prev else Xm1
    return [(M - m) * Xw + m * (Pim1 - 1) + M, (M - m) * Xmw + m * (Pim1 - 1) - m]


def dead_pieces(u1, u2):
    """M = max(u1, u2), m = min: two pieces with the constraint M - m >= 0"""
    return [('u1>=u2', u1, u2, [u1 - u2]), ('u2>=u1', u2, u1, [u2 - u1])]


def generators2(G, pc):
    return [g * mo for g in list(G) + list(pc) for mo in MONS2]


def tofl2(e, fa, fb, fc, fW):
    """a polynomial in a, b, c, W (sympy) as a polynomial in the tau variables"""
    import sympy as sp
    P = sp.Poly(sp.expand(e), U.a, U.b, U.c, sp.Symbol('W'))
    r = 0 * one2
    for mon, co in P.terms():
        t = one2 * flint.fmpq(int(sp.numer(co)), int(sp.denom(co)))
        for base, k in zip((fa, fb, fc, fW), mon):
            if k:
                t = t * base ** k
        r = r + t
    return r


def subdomains2():
    import itertools
    out = [('base', 1 + A2, 1 + B2, 1 + C2)]
    for va, vb, vc in itertools.product((1, 2, None), repeat=3):
        out.append((f'a={va or ">=3"},b={vb or ">=3"},c={vc or ">=3"}',
                    one2 * va if va else 3 + A2, one2 * vb if vb else 3 + B2, one2 * vc if vc else 3 + C2))
    return out


def alive_E(k1, k2abs, fW, Pp):
    """E = k_1 (W - m - 1) - |k_2| (m + 1) with m = 2 Pi' - 2 (|y_t| <= m, BOX-UBOUND)"""
    mbar = 2 * Pp - 2
    return k1 * (fW - mbar - 1) - k2abs * (mbar + 1)


def chain0(Lam, n0, Es, Eo, M, m):
    """tau = 0: Lambda n_0 (M - m) + E_same M - E_other m"""
    return Lam * n0 * (M - m) + Es * M - Eo * m


def chain_tau(Lam, nu, stop, Es, Eo, M, m):
    """tau >= 1: Lambda n_tau stop + E_same M - E_other m"""
    return Lam * nu * stop + Es * M - Eo * m
