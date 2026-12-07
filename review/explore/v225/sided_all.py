"""exploration v2.25: h_t <= F_t (sided bounds) propagated by every one of the 28 single-variable letters directly (no S64
two-term reduction), for any start with h_0 <= F_0. Rays: the 8 cone boundaries of F."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', '..', 'lib'))
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', '..', 'verifiers'))
import sympy as sp
import core_d as K
SL = K.singles(K.load_db()); n = K.n


def Fs(todd, X, Z, u):
    d1, d2 = u
    if d1 == 0 and d2 == 0:
        return 0
    g1, g2 = (d1 > 0) - (d1 < 0), (d2 > 0) - (d2 < 0)
    if g1 * g2 <= 0:
        pc, nc = (d1, -d2) if (g1 >= 0 and g2 <= 0) else (d2, -d1)
        poslarger = pc >= nc
        Mx, mn = (pc, nc) if poslarger else (nc, pc)
        larger = poslarger != todd
        return X * Mx + Z * mn if larger else (X - 1) * Mx + (Z + 1) * mn
    plus = g1 > 0
    larger = plus != todd
    a1, a2 = (d1, d2) if plus else (-d1, -d2)
    return (X if larger else X - 1) * max(a1, a2)


RAYS = [(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)]
if __name__ == "__main__":
    aS, Zs, Dx = sp.symbols('aS Zs Dx', nonnegative=True)
    nS = 1 + aS; Zv = 1 + Zs; Xv = Zv + 1 + Dx
    RAYS = [(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)]
    bad = 0; cnt = 0
    for todd in (False, True):
        Xn = (nS + 1) * Xv + (nS if todd else 0); Zn = (nS + 1) * Zv + (0 if todd else nS)
        for nm, (g, a, b, *_r) in SL.items():
            gg = sp.expand(g.subs(n, nS)); aa = sp.expand(a.subs(n, nS)); bb = sp.expand(b.subs(n, nS))
            for r in RAYS:
                # F_prev(g r) = |g| F_prev(sgn(g) r); the sign of g is fixed for n >= 1
                co = sp.Poly(gg + 0 * aS, aS).coeffs()
                sg = 1 if all(c >= 0 for c in co) else -1
                assert all(c * sg >= 0 for c in co)
                term = r[0] * aa + r[1] * bb + sg * gg * Fs(not todd, Xv, Zv, (sg * r[0], sg * r[1]))
                e = sp.expand(Fs(todd, Xn, Zn, r) - term)
                ok = e == 0 or all(c >= 0 for c in sp.Poly(e + 0 * aS, aS, Zs, Dx).coeffs())
                cnt += 1
                if not ok:
                    bad += 1; print('FAIL', todd, nm, r, sp.factor(e))
    print(cnt, 'checks', bad, 'fail')
