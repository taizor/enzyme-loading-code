"""v2.11 (Proposition S123, rows P145_c2 and P145): the top-tier kind-(d) family, built on lib/core_d.py (letters, rises,
last columns, the similarity map and the (C2) regions are those of Propositions S109 and S121). Reusable for
Proposition S124 (P146a: the same tails; a two-tier lower word is inside the (C2) family M >= 0)."""
import itertools
import sympy as sp
from core_d import singles, rises, last_cols, dead, domain, n, a, c, m, W, G, V1, V2, T1


G0_LETTERS = ('X:00/01', 'X:01/00', 'C1:00/01', 'C1:01/00', 'FC:00/01', 'FC:01/00')


def twelve(sing):
    """the twelve non-C0 single-variable letters with g = +-n (Proposition S123): all non-C0 letters except the six with g = 0"""
    out = sorted(x for x, v in sing.items() if x[:2] != 'C0' and sp.expand(v[0]) != 0)
    return out


def generators_t(cols, sing, letters):
    """kind (d) with the letter l on the top tier L - 1 (size m) and the alternating word S1 on tiers j + 1..L - 2 below it:
    D_{S1}( D_l c_dead + c_kp e_l(zeta) ), zeta at the corners (+-T1, +-T1), T1 = theta_{L-1} = (n_L + 1)/(W - n_L + 1)"""
    out = []
    for ci, cv in cols:
        cv = [sp.sympify(e).subs(n, c) for e in cv]
        if all(e == 0 for e in cv[:6]) or all(e == 0 for e in cv[6:]):
            continue
        for nm in letters:
            gg, aa, bb = (sp.sympify(x).subs(n, m) for x in sing[nm][:3])
            u = dead(cv, gg, aa, bb)
            exits = [(None, [sp.Integer(0)] * 9)]
            if nm[:2] in ('FC', 'C1'):
                exits = []
                for s1, s2 in itertools.product((1, -1), repeat=2):
                    z1, z2 = s1 * T1, s2 * T1; e = [sp.Integer(0)] * 9; r0 = cv[8]
                    if nm[:2] == 'FC':
                        e[0:3] = [r0 * (z1 + bb + W), r0 * (z2 - aa), r0 * gg]
                    else:
                        e[3:6] = [r0 * (-z1 - bb), r0 * (-z2 + aa + W), -r0 * gg]
                    exits.append(((s1, s2), e))
            for sg_, e in exits:
                v = dead([x + y for x, y in zip(u, e)], G, V1, V2)
                out.append(((ci, nm) + ((sg_,) if sg_ else ()), [sp.expand(x) for x in v]))
    return out


def tails_t(db, mid_gens, last_gens):
    S = singles(db)
    R = rises(db, set(mid_gens))
    Cl = last_cols(db, set(last_gens))
    Gs = generators_t(Cl, S, twelve(S))
    out = []
    for gl, g in Gs:
        gv = sp.Matrix(g)
        for rid, M in R:
            t = (M.subs(n, a) * gv).applyfunc(sp.expand)
            if any(e != 0 for e in t):
                out.append((gl, rid, list(t)))
    return S, R, Cl, Gs, out


def domain_top(mode):
    """the three (C2) regions of lib/core_d.domain for the top family: m = n_{L-1} = 1 + N1, the lower word S1 on tiers
    j+1..L-2 has its first tiers 1 + N2, 1 + N3 (M >= 0, so a two-tier S1 is included); theta_{L-1} = (n_L + 1)/(W - n_L + 1)
    exactly, no rho (Proposition S123)"""
    D = domain(mode)
    av, cv, Wd, mm = D['subs']
    lf = D['lowfacts']
    return dict(ctx=D['ctx'], subs=D['subs'], coef=D['coef'], sims=D['sims'], hn=cv + 1, hd=Wd - cv + 1, exact=True,
                lowfacts=dict(hd_minus_1=Wd - cv, P2_minus_1_minus_phi_plus_plo=lf['P2_minus_1_minus_phi_plus_plo'],
                              plo=lf['plo'], q_at_phi=lf['q_at_phi']))
