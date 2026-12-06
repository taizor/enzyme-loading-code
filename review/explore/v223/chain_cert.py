"""Search (LP) for certificates of (C1) at the cut L - 2 with the full-support chain bound (lib/chainparts.py), for mixed-sign
U parts of the class rising at L - 1. Regions: stop on tier L - 2 (region of lib/uparts, letter a), stop on tier 0
(first letters, exact), stop on 1 <= tau <= T (tau variables of lib/deadparts).
usage: python3 explore/v223/chain_cert.py UPARTS.pkl OUT.pkl"""
import sys, pickle, time
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v221'); sys.path.insert(0, 'explore/v223')
import sympy as sp, core_d as K, uparts as U, deadparts as D, chainparts as CP
from u_cert import lp
n = K.n
db = K.load_db()
SL = K.singles(db)
CHAIN, OTHER = CP.letter_table(SL, n)
H0 = []
for r in db['types']['first']:
    E = K.s53(r); v = [sp.expand(E.get(('001001', c_), 0)) for c_ in K.L1]
    if v[0] == 1: H0.append((0, v[1], v[2]))          # as (g, a, b) with g = 0: h_0(d) = max d.y

def subst(e, nv, one):
    """a polynomial in n (sympy) at n = nv (flint polynomial)"""
    P = sp.Poly(sp.expand(e), n)
    r = 0 * one
    for (k,), co in P.terms():
        r = r + int(co) * nv ** k
    return r

def stop_terms(nv, s_e, absd, X, Z, prev_even, one, letters, with_h=True):
    """terms d_tau.v + |g| sided(h_{tau-1}(sign(g) d_tau)) for each non-dominated letter and each order of |d_1|, |d_2|;
    s_e = signs of d_tau; absd = (|d_1|, |d_2|)"""
    out = []
    for g, a_, b_ in CP.prune(letters, s_e[0], s_e[1], n):
        lin = subst(a_, nv, one) * s_e[0] * absd[0] + subst(b_, nv, one) * s_e[1] * absd[1]
        gg = sp.expand(g)
        if not with_h or gg == 0:
            out.append((lin, None))
            continue
        sgn = 1 if CP._ge(gg, 0, n) else -1
        gabs = subst(sgn * gg, nv, one)
        f = (sgn * s_e[0], sgn * s_e[1])                        # signs of sign(g) d_tau
        for big in (0, 1):
            Mx, mn = (absd[0], absd[1]) if big == 0 else (absd[1], absd[0])
            larger = (f[big] > 0) if prev_even else (f[big] < 0)
            out.append((lin + gabs * CP.sided(Mx, mn, X, Z, larger), Mx - mn))
    return out

SPLITVARS = {7: [2, 0, 1, 3], 10: [2, 6, 0, 1, 3]}     # integer variables to split: C, (V), A, B, N0


def compose_all(polys, k, shift, nv):
    ctx = polys[0].context()
    gens = list(ctx.gens())
    gens[k] = gens[k] * 0 + shift if shift == 0 else gens[k] + shift
    return [p.compose(*gens) if p is not None else None for p in polys]


def certify(F, G, pc, gensf, depth=4, order=0):
    """[] (no multipliers needed), a multiplier list, a split tree ('split', var, [cert at var = 0, cert at var >= 1]), or None"""
    if U.nonneg(F):
        return []
    r = lp(F, gensf(G, [] if pc is None else [pc]))
    if r is not None or depth == 0:
        return r
    nv = len(F.context().gens())
    var = SPLITVARS[nv][order % len(SPLITVARS[nv])]
    out = []
    for shift in (0, 1):
        polys = compose_all([F] + list(G) + [pc], var, shift, nv)
        r2 = certify(polys[0], polys[1:-1], polys[-1], gensf, depth - 1, order + 1)
        if r2 is None:
            return None
        out.append(r2)
    return ('split', var, out)

def prove(u, fa, fb, fc, fa2, fb2, fc2):
    for todd in (0, 1):
        # stop on tier L - 2 (letter a), region of lib/uparts
        f = U.forms(fa, fb, fc, todd)
        f['G'] = f['G'] + [U.S0 - 10, U.S1 - 5]                  # T >= 4
        sf, s1, s2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in u)
        d1, d2 = -s1, -s2
        sg = [1 if U.nonneg(d1) else (-1 if U.nonneg(-d1) else 0), 1 if U.nonneg(d2) else (-1 if U.nonneg(-d2) else 0)]
        if 0 in sg or sg[0] == sg[1]:
            return 'signs'
        absd = (sg[0] * d1, sg[1] * d2)
        Pp, Xp = f['Pp'], f['Xp']
        Zp = 2 * Pp - 1 - Xp
        for term, pc in stop_terms(fa, sg, absd, Xp, Zp, todd == 0, U.one, OTHER):
            if certify(sf - term, f['G'], pc, U.generators) is None:
                return f'L-2 {todd}'
        # stop on tier 0: first letters, chain over tiers 1..T and the tier L - 2
        Pneg = absd[0] if sg[0] < 0 else absd[1]; Ppos = absd[0] if sg[0] > 0 else absd[1]
        s0 = (-1) ** ((todd + 1) % 2)                            # d_0 = (-1)^{T + 1} d
        Lam0 = 1 + U.S0 + U.S1
        Spar, Soth = (U.S0, U.S1) if todd else (U.S1, U.S0)
        for term, pc in stop_terms(1 + U.N0, (s0 * sg[0], s0 * sg[1]), absd, None, None, None, U.one, H0, with_h=False):
            C = (fa + 1) * (Lam0 * term + Spar * Ppos + Soth * Pneg) + fa * Pneg
            if certify(sf - C, f['G'], pc, U.generators) is None:
                return f'0 {todd}'
    for todd in (0, 1):
        for tauodd in (0, 1):
            f = D.tau_forms(fa2, fb2, fc2, todd, tauodd)
            f['G'] = f['G'] + [f['S0'] - 10, f['S1'] - 5, f['Pi'] - 16]   # T >= 4
            sf, s1, s2 = (D.tofl2(x, fa2, fb2, fc2, f['fW']) for x in u)
            d1, d2 = -s1, -s2
            sg = [1 if U.nonneg(d1) else (-1 if U.nonneg(-d1) else 0), 1 if U.nonneg(d2) else (-1 if U.nonneg(-d2) else 0)]
            if 0 in sg or sg[0] == sg[1]:
                return 'signs tau'
            absd = (sg[0] * d1, sg[1] * d2)
            Pneg = absd[0] if sg[0] < 0 else absd[1]; Ppos = absd[0] if sg[0] > 0 else absd[1]
            st = -1 if tauodd == todd else 1                     # d_tau = (-1)^{T + 1 - tau} d
            Xm1, Pim1 = f['Xm1'], f['Pim1']
            Zm1 = 2 * Pim1 - 1 - Xm1
            for term, pc in stop_terms(f['nu'], (st * sg[0], st * sg[1]), absd, Xm1, Zm1, tauodd == 1, D.one2, OTHER):
                C = (fa2 + 1) * (f['Lam'] * term + D.E1 * Ppos + D.E2 * Pneg) + fa2 * Pneg
                if certify(sf - C, f['G'], pc, D.generators2) is None:
                    return f'tau {todd} {tauodd}'
    return True

if __name__ == '__main__':
    t0 = time.time()
    us = pickle.load(open(sys.argv[1], 'rb'))
    res = {}
    for u in us:
        r = prove(u, 1 + U.A, 1 + U.B, 1 + U.C, 1 + D.A2, 1 + D.B2, 1 + D.C2)
        res[u] = r
        print(r, round(time.time() - t0), flush=True)
    pickle.dump(res, open(sys.argv[2], 'wb'))


def prove_split(u):
    """base domain, else the 27 subdomains (same order for both region kinds)"""
    r = prove(u, 1 + U.A, 1 + U.B, 1 + U.C, 1 + D.A2, 1 + D.B2, 1 + D.C2)
    if r is True:
        return 'base'
    for (nm, fa, fb, fc), (nm2, fa2, fb2, fc2) in zip(U.subdomains()[1:], D.subdomains2()[1:]):
        r2 = prove(u, fa, fb, fc, fa2, fb2, fc2)
        if r2 is not True:
            return f'{r} | split {nm}: {r2}'
    return 'split'
