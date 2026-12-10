"""(explore, v2.28) stop on tier L - 2 for the 32 vertex-type U parts, with the small-side options dominated by the flip
(chain carrier) instead of the sided bound: an option l with ratio |g| <= n acting on the smaller side S of h_{L-3} is
dropped when (n + 1 - |g|) Lc >= d.v_l - d.v_flip, Lc a lower bound of S (a constant letter of tier L - 3)."""
import sys, json, time
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v221'); sys.path.insert(0, 'explore/v223')
import sympy as sp
import chain_cert as CC
import uparts as U, chainparts as CP
n = CC.n


def terms_l2(fa, sg, absd, Xp, Zp, prev_even):
    out, dropped = [], 0
    chv = CP.chain_value(CC.CHAIN, sg[0], sg[1], n)
    lin_f = CC.subst(chv[0], fa, U.one) * absd[0] + CC.subst(chv[1], fa, U.one) * absd[1]
    for g, a_, b_ in CP.prune(CC.OTHER, sg[0], sg[1], n):
        lin = CC.subst(a_, fa, U.one) * sg[0] * absd[0] + CC.subst(b_, fa, U.one) * sg[1] * absd[1]
        gg = sp.expand(g)
        if gg == 0:
            out.append((lin, None)); continue
        sgn = 1 if CP._ge(gg, 0, n) else -1
        gabs = CC.subst(sgn * gg, fa, U.one)
        f = (sgn * sg[0], sgn * sg[1])
        Lc = 2 * absd[0] + absd[1] if f[0] > 0 else absd[0] + 2 * absd[1]
        for big in (0, 1):
            Mx, mn = (absd[0], absd[1]) if big == 0 else (absd[1], absd[0])
            larger = (f[big] > 0) if prev_even else (f[big] < 0)
            if larger:
                out.append((lin + gabs * CP.sided(Mx, mn, Xp, Zp, True), Mx - mn))
            else:
                out.append(('DOM', (fa + 1 - gabs) * Lc - (lin - lin_f), Mx - mn))
    return out


def stop_l2(u, fa, fb, fc):
    res = []
    for todd in (0, 1):
        f = U.forms(fa, fb, fc, todd)
        G = f['G'] + [U.S0 - 10, U.S1 - 5]
        sf, s1, s2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in u)
        d1, d2 = -s1, -s2
        sg = [1 if U.nonneg(d1) else (-1 if U.nonneg(-d1) else 0), 1 if U.nonneg(d2) else (-1 if U.nonneg(-d2) else 0)]
        if 0 in sg or sg[0] == sg[1]:
            return 'signs'
        absd = (sg[0] * d1, sg[1] * d2)
        Pp, Xp = f['Pp'], f['Xp']
        Zp = 2 * Pp - 1 - Xp
        for t in terms_l2(fa, sg, absd, Xp, Zp, todd == 0):
            if t[0] == 'DOM':
                ok = CC.certify(t[1], G, t[2], U.generators) is not None
                res.append(('dom', todd, ok))
            else:
                ok = CC.certify(sf - t[0], G, t[1], U.generators) is not None
                res.append(('term', todd, ok))
    return res


if __name__ == '__main__':
    d = json.load(open('research/S88_RESIDUE.json'))
    t0 = time.time()
    for p in d['parts']:
        if 'OPEN' not in p['status']:
            continue
        u = tuple(sp.sympify(x, locals={'a': U.a, 'b': U.b, 'c': U.c, 'W': CC.K.W}) for x in p['tail'].split('|'))
        for nm, fa, fb, fc in U.subdomains():
            r = stop_l2(u, fa, fb, fc)
            print(nm, r, round(time.time() - t0), flush=True)
        break
