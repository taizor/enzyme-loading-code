"""v2.28: (C1) for the 32 vertex-type U parts of the class rising at L - 1 (Theorem S88, Propositions S80, S81),
cut L - 2, by the exact chain decomposition of h_{L-2} (notes/VERTEX.md). Shared by the certificate search
(explore/v228/vertex_cert.py) and the verifier (verifiers/verify_vertex.py); the verifier re-derives the lemmas.

h_t(d) = max over the letters l of tier t of d.v_l + |g_l| h_{t-1}(sign(g_l) d) (Lemma S64), h_0 from the first letters.
Take the first letter from the top that is not a chain carrier (ratio -(n + 1)); with the chain carriers above it,
    h_{L-2}(d) <= max over the stop tier tau of  C_tau = (value of the stop letter at tau) carried up the chain,
the stop letter bounded by PREM-SIDED (h at the larger side = X M + Z m exactly, smaller side <= (X - 1) M + (Z + 1) m).
At tau = L - 2 an option on the smaller side of h_{L-3} with ratio |g| <= n may instead be dropped: if
(n + 1 - |g|) Lc >= d.v - d.v_flip, with Lc <= h_{L-3} at the smaller side (a constant letter of tier L - 3), it is at most
the chain carrier on the same or on the larger side, i.e. covered by the stops tau < L - 2.

Regions: stop on L - 2 at odd T and stop on 0: lib/uparts (cut L - 3); stop on L - 2 at even T: the tau = 1 slice of
lib/deadparts (n_1 explicit) with the extra last form 'L+1'; stops 1 <= tau <= T: lib/deadparts, with the slices tau = 1
(h_0 exact, extra form) and tau >= 3 for odd tau at even T.
"""
import sympy as sp
import flint
import core_d as K
import uparts as U
import deadparts as D

n = K.n
_u = sp.Symbol('u_', nonnegative=True)


def ge(p, q):
    """p >= q for every integer n >= 1"""
    e = sp.expand((p - q).subs(n, 1 + _u))
    return e == 0 or all(c >= 0 for c in sp.Poly(e, _u).coeffs())


def tables(SL, db):
    chain, other = set(), set()
    for nm, (g, a_, b_, M1, M2, rid) in SL.items():
        key = (sp.expand(g), sp.expand(a_), sp.expand(b_))
        (chain if sp.expand(key[0] + n + 1) == 0 else other).add(key)
    H0 = []
    for r in db['types']['first']:
        E = K.s53(r)
        v = [sp.expand(sp.sympify(E.get(('001001', c_), 0))) for c_ in K.L1]
        if v[0] == 1:
            H0.append((0, v[1], v[2]))
    return sorted(chain, key=str), sorted(other, key=str), H0


def prune(cands, s1, s2):
    keep = []
    for k, (g, a_, b_) in enumerate(cands):
        dom = False
        for j, (g2, a2, b2) in enumerate(cands):
            if j == k or sp.expand(g2 - g) != 0:
                continue
            if ge(s1 * a2, s1 * a_) and ge(s2 * b2, s2 * b_) and (j < k or not (ge(s1 * a_, s1 * a2) and ge(s2 * b_, s2 * b2))):
                dom = True
                break
        if not dom:
            keep.append((g, a_, b_))
    return keep


def chain_value(chain, s1, s2):
    best = None
    for g, a_, b_ in chain:
        val = (s1 * a_, s2 * b_)
        if best is None or (ge(val[0], best[0]) and ge(val[1], best[1])):
            best = val
        elif not (ge(best[0], val[0]) and ge(best[1], val[1])):
            return None
    return best


def sided(M, m, X, Z, larger):
    return X * M + Z * m if larger else (X - 1) * M + (Z + 1) * m


def subst(e, nv, one):
    P = sp.Poly(sp.expand(e), n)
    r = 0 * one
    for (k,), co in P.terms():
        r = r + int(co) * nv ** k
    return r


TAU1 = None


def _maps():
    global TAU1, TAU3
    A2_, B2_, C2_, N0_, R0_, R1_, V_, E1_, E2_, w_ = D.ctx2.gens()
    TAU1 = [A2_, B2_, C2_, N0_, 0 * A2_, 0 * A2_, V_, 5 + E1_, 2 + E2_, w_]      # tau = 1, T even >= 4
    TAU3 = [A2_, B2_, C2_, N0_, 2 + R0_, 1 + R1_, V_, 1 + E1_, E2_, w_]          # tau odd >= 3, T even


_maps()


def extra_even(f, fa, fb, fc):
    """the extra last form of even T (lib/h1 'L+1') in the tau = 1 slice: n_1 = nu, segment 2..T"""
    nu, Lam, n0v = f['nu'], f['Lam'], f['n0']
    e2x = (nu * Lam + D.E1) * (fa + 1) * (fb + 1) + fb
    bx = n0v * nu * Lam * (fa + 1) * (fb + 1) * (fc + 1) + fc * (2 * e2x + 1) + (D.E2 * (fa + 1) * (fb + 1) + fa * (fb + 1)) * (fc + 1)
    dx = (fb + 1) * (n0v * nu * Lam * (fa + 1) + D.E2 * (fa + 1) + fa)
    return bx, dx


def qforms(f, fa, fb, n0, Pi):
    """Q_0 and Q_{L-2} of Theorem 25 (z = W + 1): z^2 - beta_k (z + 1) + delta_k, delta_k = (2 n_k Pi_k + 1) M_k - 1
    (rule forms): delta_0 = (2 n_0 + 1) Pi (a + 1)(b + 1) - 1, delta_{L-2} = (2 a Pi' + 1)(b + 1) - 1, Pi = pr(1, T),
    Pi' = pr(0, T) = (n_0 + 1) Pi"""
    z = f['z']
    d0 = (2 * n0 + 1) * Pi * (fa + 1) * (fb + 1) - 1
    dL2 = (2 * fa * (n0 + 1) * Pi + 1) * (fb + 1) - 1
    return [z * z - f['beta']['0'] * (z + 1) + d0, z * z - f['beta']['L-2'] * (z + 1) + dL2]


def _signs(d1, d2, test=lambda p: p):
    sg = [1 if U.nonneg(test(d1)) else (-1 if U.nonneg(test(-d1)) else 0), 1 if U.nonneg(test(d2)) else (-1 if U.nonneg(test(-d2)) else 0)]
    return None if 0 in sg or sg[0] == sg[1] else sg


def _l2_items(T, sg, absd, fa, one, X, Z, prev_even, letters=None, dom=True):
    """terms of the stop on L - 2: ('t', bound) or ('alt', sided bound, dominance polynomial); each with its piece pc"""
    CHAIN, OTHER = T[0], T[1]
    chv = chain_value(CHAIN, sg[0], sg[1])
    lin_f = subst(chv[0], fa, one) * absd[0] + subst(chv[1], fa, one) * absd[1]
    out = []
    for g, a_, b_ in prune(OTHER if letters is None else letters, sg[0], sg[1]):
        lin = subst(a_, fa, one) * sg[0] * absd[0] + subst(b_, fa, one) * sg[1] * absd[1]
        gg = sp.expand(g)
        if gg == 0:
            out.append(('t', lin, None))
            continue
        sgn = 1 if ge(gg, 0) else -1
        gabs = subst(sgn * gg, fa, one)
        fs = (sgn * sg[0], sgn * sg[1])
        Lc = 2 * absd[0] + absd[1] if fs[0] > 0 else absd[0] + 2 * absd[1]
        for big in (0, 1):
            Mx, mn = (absd[0], absd[1]) if big == 0 else (absd[1], absd[0])
            larger = (fs[big] > 0) if prev_even else (fs[big] < 0)
            if larger:
                out.append(('t', lin + gabs * sided(Mx, mn, X, Z, True), Mx - mn))
            elif not dom:
                out.append(('t', lin + gabs * sided(Mx, mn, X, Z, False), Mx - mn))
            else:
                out.append(('alt', lin + gabs * sided(Mx, mn, X, Z, False), (fa + 1 - gabs) * Lc - (lin - lin_f), Mx - mn))
    return out


def _stop_terms(T, nv, s_e, absd, X, Z, prev_even, one, letters, with_h=True):
    out = []
    for g, a_, b_ in prune(letters, s_e[0], s_e[1]):
        lin = subst(a_, nv, one) * s_e[0] * absd[0] + subst(b_, nv, one) * s_e[1] * absd[1]
        gg = sp.expand(g)
        if not with_h or gg == 0:
            out.append((lin, None))
            continue
        sgn = 1 if ge(gg, 0) else -1
        gabs = subst(sgn * gg, nv, one)
        f = (sgn * s_e[0], sgn * s_e[1])
        for big in (0, 1):
            Mx, mn = (absd[0], absd[1]) if big == 0 else (absd[1], absd[0])
            larger = (f[big] > 0) if prev_even else (f[big] < 0)
            out.append((lin + gabs * sided(Mx, mn, X, Z, larger), Mx - mn))
    return out


def _stop_h0(T, nv, s_e, absd, n0p, letters=None):
    out = []
    for g, a_, b_ in prune(T[1] if letters is None else letters, s_e[0], s_e[1]):
        lin = subst(a_, nv, D.one2) * s_e[0] * absd[0] + subst(b_, nv, D.one2) * s_e[1] * absd[1]
        gg = sp.expand(g)
        if gg == 0:
            out.append((lin, None))
            continue
        sgn = 1 if ge(gg, 0) else -1
        gabs = subst(sgn * gg, nv, D.one2)
        for (_, y1, y2) in T[2]:
            out.append((lin + gabs * (subst(y1, n0p, D.one2) * sgn * s_e[0] * absd[0] + subst(y2, n0p, D.one2) * sgn * s_e[1] * absd[1]), None))
    return out


def inequalities(T, u, sub_u, sub_d, letters=None, h0=None, dom=True, qx=False):
    """every inequality F >= 0 (with its generator list) whose truth gives (C1) for the U part u = (s_f, s_U1, s_U2) on the
    subdomain (sub_u: lib/uparts (fa, fb, fc); sub_d: the same subdomain in lib/deadparts). Yields
    (key, kind, polys, G, pcs, region): kind 'one' (polys = [F]) or 'alt' (polys = [F_sided, F_dom]: one of them suffices)."""
    fa, fb, fc = sub_u
    fa2, fb2, fc2 = sub_d
    for todd in (0, 1):
        f = U.forms(fa, fb, fc, todd)
        G = f['G'] + [U.S0 - 10, U.S1 - 5]                       # T >= 4 (U-T4)
        if qx:
            G = G + qforms(f, fa, fb, 1 + U.N0, 1 + U.S0 + U.S1)
        sf, s1, s2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in u)
        sg = _signs(-s1, -s2)
        if sg is None:
            raise ValueError('signs')
        absd = (-sg[0] * s1, -sg[1] * s2)
        # stop on tier L - 2
        if todd == 1:
            Pp, Xp = f['Pp'], f['Xp']
            Zp = 2 * Pp - 1 - Xp
            for k, it in enumerate(_l2_items(T, sg, absd, fa, U.one, Xp, Zp, False, letters, dom)):
                if it[0] == 't':
                    yield (('L-2', todd, k), 'one', [sf - it[1]], G, [] if it[2] is None else [it[2]], 'U')
                else:
                    yield (('L-2', todd, k), 'alt', [sf - it[1], it[2]], G, [it[3]], 'U')
        else:
            g1 = D.tau_forms(fa2, fb2, fc2, 0, 1)
            G1 = g1['G'] + [g1['S0'] - 10, g1['S1'] - 5, g1['Pi'] - 16]
            if qx:
                G1 = G1 + qforms(g1, fa2, fb2, g1['n0'], g1['Pi'])
            bx, dx = extra_even(g1, fa2, fb2, fc2)
            z = g1['z']
            G1 = G1 + [z * z - bx * z - (bx - dx), z - bx, D.w2 * (z - bx), z * (z - bx)]
            comp = lambda p: p.compose(*TAU1) if p is not None else None
            G1c = [comp(x) for x in G1]
            sf2, t1, t2 = (D.tofl2(x, fa2, fb2, fc2, g1['fW']) for x in u)
            sg2 = _signs(-t1, -t2, comp)
            if sg2 != sg:
                raise ValueError('signs tau1')
            absd2 = (-sg[0] * t1, -sg[1] * t2)
            Pp2 = (g1['n0'] + 1) * g1['Pi']
            Xp2 = Pp2 + g1['S0']
            Zp2 = 2 * Pp2 - 1 - Xp2
            for k, it in enumerate(_l2_items(T, sg, absd2, fa2, D.one2, Xp2, Zp2, True, letters, dom)):
                pcs = [] if it[-1] is None else [comp(it[-1])]
                if it[0] == 't':
                    yield (('L-2', todd, k), 'one', [comp(sf2 - it[1])], G1c, pcs, 'D')
                else:
                    yield (('L-2', todd, k), 'alt', [comp(sf2 - it[1]), comp(it[2])], G1c, pcs, 'D')
        # stop on tier 0
        Pneg = absd[0] if sg[0] < 0 else absd[1]
        Ppos = absd[0] if sg[0] > 0 else absd[1]
        s0 = (-1) ** ((todd + 1) % 2)
        Lam0 = 1 + U.S0 + U.S1
        Spar, Soth = (U.S0, U.S1) if todd else (U.S1, U.S0)
        for k, (term, pc) in enumerate(_stop_terms(T, 1 + U.N0, (s0 * sg[0], s0 * sg[1]), absd, None, None, None, U.one, T[2] if h0 is None else h0, with_h=False)):
            C = (fa + 1) * (Lam0 * term + Spar * Ppos + Soth * Pneg) + fa * Pneg
            yield (('0', todd, k), 'one', [sf - C], G, [] if pc is None else [pc], 'U')
        # stops 1 <= tau <= T
        for tauodd in (0, 1):
            cases = [('gen', None)] if (todd, tauodd) != (0, 1) else [('tau1', TAU1), ('tau3', TAU3)]
            for cname, cmap in cases:
                g2 = D.tau_forms(fa2, fb2, fc2, todd, tauodd)
                G2 = g2['G'] + [g2['S0'] - 10, g2['S1'] - 5, g2['Pi'] - 16]
                if qx:
                    G2 = G2 + qforms(g2, fa2, fb2, g2['n0'], g2['Pi'])
                if cname == 'tau1':
                    bx, dx = extra_even(g2, fa2, fb2, fc2)
                    z = g2['z']
                    G2 = G2 + [z * z - bx * z - (bx - dx), z - bx, D.w2 * (z - bx), z * (z - bx)]
                comp = (lambda p: p) if cmap is None else (lambda p, cm=cmap: p.compose(*cm) if p is not None else None)
                sf2, t1, t2 = (D.tofl2(x, fa2, fb2, fc2, g2['fW']) for x in u)
                sgt = _signs(-t1, -t2)
                if sgt != sg:
                    raise ValueError('signs tau')
                absd2 = (-sg[0] * t1, -sg[1] * t2)
                Pn = absd2[0] if sg[0] < 0 else absd2[1]
                Pq = absd2[0] if sg[0] > 0 else absd2[1]
                st = -1 if tauodd == todd else 1
                Zm1 = 2 * g2['Pim1'] - 1 - g2['Xm1']
                if cname == 'tau1':
                    terms = _stop_h0(T, g2['nu'], (st * sg[0], st * sg[1]), absd2, g2['n0'], letters)
                else:
                    terms = _stop_terms(T, g2['nu'], (st * sg[0], st * sg[1]), absd2, g2['Xm1'], Zm1, tauodd == 1, D.one2, T[1] if letters is None else letters)
                Gc = [comp(x) for x in G2]
                for k, (term, pc) in enumerate(terms):
                    C = (fa2 + 1) * (g2['Lam'] * term + D.E1 * Pq + D.E2 * Pn) + fa2 * Pn
                    yield (('tau', todd, tauodd, cname, k), 'one', [comp(sf2 - C)], Gc, [] if pc is None else [comp(pc)], 'D')


def check_cert(F, G, gens_fn, pcs, cert, region):
    """cert: [] (F >= 0 coefficientwise), a multiplier list [(k, num, den)], or ['split', var, [c0, c1]] (var = 0 / var >= 1)"""
    if cert == []:
        return U.nonneg(F)
    if cert and cert[0] == 'split':
        _, var, (c0, c1) = cert
        ctxg = list((U.ctx if region == 'U' else D.ctx2).gens())
        ok = True
        for shift, cc in ((0, c0), (1, c1)):
            gg = list(ctxg)
            gg[var] = gg[var] * 0 if shift == 0 else gg[var] + 1
            Fs = F.compose(*gg)
            Gs = [x.compose(*gg) for x in G]
            ps = [x.compose(*gg) for x in pcs]
            ok = ok and check_cert(Fs, Gs, gens_fn, ps, cc, region)
        return ok
    gens = gens_fn(G, pcs)
    if not isinstance(cert, list) or any(not (isinstance(x, list) and len(x) == 3 and isinstance(x[0], int) and 0 <= x[0] < len(gens) and x[2] > 0) for x in cert):
        return False                                  # v2.28: a malformed or out-of-range certificate is rejected, not an error
    return U.check_mult(F, gens, cert)
