"""(explore, v2.28) stop on tier L - 2, even T, in the tau = 1 slice (n_1 explicit) with the extra last form 'L+1'."""
import sys, json, time
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v221'); sys.path.insert(0, 'explore/v223'); sys.path.insert(0, 'explore/v228')
import sympy as sp
import chain_cert as CC, stop_l2 as SL2
import uparts as U, deadparts as D, chainparts as CP


def check_part(u, fa2, fb2, fc2):
    out = []
    f = D.tau_forms(fa2, fb2, fc2, 0, 1)
    G = f['G'] + [f['S0'] - 10, f['S1'] - 5, f['Pi'] - 16]
    bx, dx = CC.extra_even(f, fa2, fb2, fc2)
    z = f['z']
    G = G + [z * z - bx * z - (bx - dx), z - bx, D.w2 * (z - bx), z * (z - bx)]
    comp = lambda p: p.compose(*CC.TAU1) if p is not None else None
    sf, s1, s2 = (D.tofl2(x, fa2, fb2, fc2, f['fW']) for x in u)
    d1, d2 = -s1, -s2
    sg = [1 if U.nonneg(comp(d1)) else (-1 if U.nonneg(comp(-d1)) else 0), 1 if U.nonneg(comp(d2)) else (-1 if U.nonneg(comp(-d2)) else 0)]
    absd = (sg[0] * d1, sg[1] * d2)
    n0 = f['n0']
    Pp = (n0 + 1) * f['Pi']
    Xp = Pp + f['S0']
    Zp = 2 * Pp - 1 - Xp
    Gc = [comp(x) for x in G]
    # the terms of the stop on L - 2 (D.one2 as the unit)
    chv = CP.chain_value(CC.CHAIN, sg[0], sg[1], CC.n)
    lin_f = CC.subst(chv[0], fa2, D.one2) * absd[0] + CC.subst(chv[1], fa2, D.one2) * absd[1]
    for g, a_, b_ in CP.prune(CC.OTHER, sg[0], sg[1], CC.n):
        lin = CC.subst(a_, fa2, D.one2) * sg[0] * absd[0] + CC.subst(b_, fa2, D.one2) * sg[1] * absd[1]
        gg = sp.expand(g)
        if gg == 0:
            out.append(('c', CC.certify(comp(sf - lin), Gc, None, D.generators2) is not None)); continue
        sgn = 1 if CP._ge(gg, 0, CC.n) else -1
        gabs = CC.subst(sgn * gg, fa2, D.one2)
        fs = (sgn * sg[0], sgn * sg[1])
        Lc = 2 * absd[0] + absd[1] if fs[0] > 0 else absd[0] + 2 * absd[1]
        for big in (0, 1):
            Mx, mn = (absd[0], absd[1]) if big == 0 else (absd[1], absd[0])
            larger = fs[big] > 0                                     # prev_even (T even)
            if larger:
                out.append(('t', CC.certify(comp(sf - lin - gabs * CP.sided(Mx, mn, Xp, Zp, True)), Gc, comp(Mx - mn), D.generators2) is not None))
            else:
                out.append(('d', CC.certify(comp((fa2 + 1 - gabs) * Lc - (lin - lin_f)), Gc, comp(Mx - mn), D.generators2) is not None))
    return out


if __name__ == '__main__':
    d = json.load(open('research/S88_RESIDUE.json'))
    loc = {'a': U.a, 'b': U.b, 'c': U.c, 'W': CC.K.W}
    sub = dict((nm, (fa, fb, fc)) for nm, fa, fb, fc in D.subdomains2())
    t0 = time.time()
    for p in d['parts']:
        if 'OPEN' not in p['status']:
            continue
        u = tuple(sp.sympify(x, locals=loc) for x in p['tail'].split('|'))
        r = check_part(u, *sub[sys.argv[1] if len(sys.argv) > 1 else 'a=>=3,b=>=3,c=>=3'])
        print(all(x[1] for x in r), [x for x in r if not x[1]], round(time.time() - t0), flush=True)
