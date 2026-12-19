#!/usr/bin/env python3
"""Phase 12: multiplier certificates for the chain-stop inequalities of the 32 vertex classes (EnzymeLoadingLean/Vx*.lean).

z-free formulation: z = W + 1 is a region variable (z >= 0); the forms of Theorem 25 enter only as constraints
(Q forms, z - beta, z (z - beta)).  Regions (variables all >= 0):
  U  (stop on L - 2 at odd T, stop on 0):  A, B, C, N0, S0, S1, Z
  D  (stops 1 <= tau <= T, stop on L - 2 at even T in the slice tau = 1):  A, B, C, N0, R0, R1, V, E1, E2, Z
Inputs: the Lean data of the repository only (letters: LetterData.lean; U parts: converter/leandata.py).  The LP only
proposes multipliers; every certificate is checked exactly here and again by the Lean kernel.
Usage: python3 -I converter/vx_search.py <repo> <out.json> u ..."""
import sys, os, re, json, time, itertools
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leandata
import flint
import numpy as np
from scipy.optimize import linprog

VU = ('A', 'B', 'C', 'N0', 'S0', 'S1', 'Z')
VD = ('A', 'B', 'C', 'N0', 'R0', 'R1', 'V', 'E1', 'E2', 'Z')
CU = flint.fmpq_mpoly_ctx.get(VU, 'lex')
CD = flint.fmpq_mpoly_ctx.get(VD, 'lex')

def letters(repo):
    src = open(os.path.join(repo, 'EnzymeLoadingLean', 'LetterData.lean')).read()
    L = [tuple(int(x) for x in m.group(1).split(',')) for m in re.finditer(r'⟨([^⟩]*)⟩', src.split('def letterData')[1])]
    assert len(L) == 37
    return L

def H0pts(n0, one):
    return [(0 * one, 0 * one), (n0, -n0), (-n0, n0), (one, 0 * one), (0 * one, one), (n0 + 1, -n0), (-n0, n0 + 1),
            (1 - n0, n0), (n0, 1 - n0)]
H0LIN = [((0, 0), (0, 0)), ((0, 1), (0, -1)), ((0, -1), (0, 1)), ((1, 0), (0, 0)), ((0, 0), (1, 0)), ((1, 1), (0, -1)),
         ((0, -1), (1, 1)), ((1, -1), (0, 1)), ((0, 1), (1, -1))]   # (y1, y2) as (const, n0-coeff)

def cut_forms(a, b, c, todd, n0, Pi, S0, S1, z):
    Pp = (n0 + 1) * Pi; Xp = Pp + S0; Zp = n0 * Pi + S1
    d1 = (a + 1) * S0 + (1 if todd else a)
    bL1 = b * ((a + 1) * Pp * (c + 2) + c * d1); dL1 = 2 * b * (a + 1) * Pp
    d2 = S0 + (0 if todd else 1)
    bL2 = a * ((Pp - d2) * (b + 1) * (c + 2) + 2 * d2 * (b + 1) * (c + 1)) + b * (c + 1)
    Spar, Soth = (S0, S1) if todd else (S1, S0)
    b0 = n0 * Pi * (a + 1) * (b + 1) * (c + 2) + (a + 1) * (b + 1) * ((c + 1) * Spar + Soth) + a * (b + 1) + b * (c + 1)
    if todd:
        e = (b + 1) * (a + 1) * S0 + b
        bL = (c + 1) * (b + 1) * ((a + 1) * Zp + a) + c * (2 * e + 1)
        bmd = bL - (b + 1) * ((a + 1) * Zp + a)
    else:
        X = (a + 1) * Xp + a; Zc = (a + 1) * Zp
        bL = c * (b + 1) * X + Zc + c
        bmd = Zc * c * (b - 1) + 2 * b * c * (X - (a + 1) * Pp) + b * c
    G = [('QL1', z * z - bL1 * (z + 1) + dL1), ('QL', z * z - bL * z - bmd)]
    for nm, be in (('L1', bL1), ('L2', bL2), ('0', b0), ('L', bL)):
        G += [('z-b' + nm, z - be), ('zz-b' + nm, z * (z - be))]
    return dict(Pp=Pp, Xp=Xp, Zp=Zp, G=G, Spar=Spar, Soth=Soth)

def region_U(todd):
    A, B, C, N0, S0, S1, Z = CU.gens()
    one = CU.from_dict({(0,) * 7: 1})
    a, b, c, n0 = 1 + A, 1 + B, 1 + C, 1 + N0
    Pi = 1 + S0 + S1
    f = cut_forms(a, b, c, todd, n0, Pi, S0, S1, Z)
    f.update(a=a, b=b, c=c, n0=n0, z=Z, one=one, Pi=Pi, S0=S0, S1=S1, vars=CU.gens(), ctx=CU)
    return f

def region_D(todd, tauodd, slice_=None):
    """slice_: None (generic), 'tau1' (R0 = R1 = 0, E1 = 1 + E1'), 'tau3' (R0 = 2 + R0', R1 = 1 + R1', E1 = 1 + E1')"""
    A, B, C, N0, R0v, R1v, V, E1v, E2v, Z = CD.gens()
    one = CD.from_dict({(0,) * 10: 1})
    R0, R1, E1, E2 = R0v, R1v, E1v, E2v
    if slice_ == 'tau1': R0, R1, E1 = 0 * one, 0 * one, 1 + E1v
    if slice_ == 'tau3': R0, R1, E1 = 2 + R0v, 1 + R1v, 1 + E1v
    a, b, c, n0, nu = 1 + A, 1 + B, 1 + C, 1 + N0, 1 + V
    Ppre = 1 + R0 + R1; Pim1 = (n0 + 1) * Ppre; Xm1 = Pim1 + R0
    Lam = 1 + E1 + E2
    Eodd, Eeven = (E1, E2) if todd else (E2, E1)
    S0 = R0 * (nu + 1) * Lam + (nu * Lam if tauodd else 0) + Eodd
    S1 = R1 * (nu + 1) * Lam + (0 if tauodd else nu * Lam) + Eeven
    Pi = Ppre * (nu + 1) * Lam
    f = cut_forms(a, b, c, todd, n0, Pi, S0, S1, Z)
    dt = R0 + (1 if tauodd else 0)
    bt = nu * ((Pim1 - dt) * Lam * (a + 1) * (b + 1) * (c + 2) + 2 * dt * Lam * (a + 1) * (b + 1) * (c + 1)) \
        + (a + 1) * (b + 1) * ((c + 1) * E1 + E2) + a * (b + 1) + b * (c + 1)
    dlt = (2 * nu * Pim1 + 1) * Lam * (a + 1) * (b + 1) - 1
    f['G'] = f['G'] + [('Qt', Z * Z - bt * (Z + 1) + dlt), ('z-bt', Z - bt), ('zz-bt', Z * (Z - bt))]
    if slice_ == 'tau1':
        e2x = (nu * Lam + E1) * (a + 1) * (b + 1) + b
        bx = n0 * nu * Lam * (a + 1) * (b + 1) * (c + 1) + c * (2 * e2x + 1) + (E2 * (a + 1) * (b + 1) + a * (b + 1)) * (c + 1)
        dx = (b + 1) * (n0 * nu * Lam * (a + 1) + E2 * (a + 1) + a)
        f['G'] = f['G'] + [('Qx', Z * Z - bx * Z - (bx - dx)), ('z-bx', Z - bx), ('zz-bx', Z * (Z - bx))]
    f.update(a=a, b=b, c=c, n0=n0, nu=nu, Lam=Lam, E1=E1, E2=E2, Pim1=Pim1, Xm1=Xm1, z=Z, one=one, vars=CD.gens(), ctx=CD)
    return f

def kpoly(p, b, c, W, one):
    r = 0 * one
    for co, k in p:
        r = r + co * b ** leandata.dig(k, 0) * c ** leandata.dig(k, 1) * W ** leandata.dig(k, 2)
    return r

def piece(M, m, X, Z, larger):
    return X * M + Z * m if larger else (X - 1) * M + (Z + 1) * m

def dominated(l, l2, s):
    """letter l is dominated by l2 for offsets on a direction of sign pattern s (same g; for every n >= 1)"""
    if (l[0], l[1]) != (l2[0], l2[1]): return False
    d = [(l2[2] - l[2], l2[3] - l[3]), (l2[4] - l[4], l2[5] - l[5])]   # (const, n) of v2 - v
    return all(s[i] * (d[i][0] + d[i][1]) >= 0 and s[i] * d[i][1] >= 0 for i in (0, 1))

def prune(Ls, s):
    keep = []
    for k, l in enumerate(Ls):
        if not any(j != k and dominated(l, l2, s) and (j < k or not dominated(l2, l, s)) for j, l2 in enumerate(Ls)):
            keep.append(l)
    return keep

def stop_items(Ls, nv, s_e, absd, X, Z, prev_even, one):
    """the letters of the stop tier acting on the direction e = (s_e[0] |d1|, s_e[1] |d2|) of the sign pattern s_e;
    PREM-SIDED at the tier below (X, Z), parity prev_even (larger side = +e_big at even tier).  big: index of the larger
    modulus (given by the key).  Returns (letter, bound)."""
    out = []
    for l in prune(Ls, s_e):
        gc, gn, ac, an, bc, bn = l
        lin = (ac + an * nv) * s_e[0] * absd[0] + (bc + bn * nv) * s_e[1] * absd[1]
        if gc == 0 and gn == 0:
            out.append((l, lin)); continue
        sgn = 1 if (gc + gn * 2 >= 0 and gc + gn >= 0) else -1
        gabs = sgn * (gc + gn * nv)
        out.append((l, gabs, lin, (sgn * s_e[0], sgn * s_e[1])))
    return out

def h0_items(n0, sv, absd, one):
    """h_0 on the direction (sv[0] |d1|, sv[1] |d2|): the nine points (pruned by domination)"""
    pts = H0LIN
    keep = []
    for k, p in enumerate(pts):
        dom = False
        for j, q in enumerate(pts):
            if j == k: continue
            ge = all(sv[i] * (q[i][0] - p[i][0] + q[i][1] - p[i][1]) >= 0 and sv[i] * (q[i][1] - p[i][1]) >= 0 for i in (0, 1))
            le = all(sv[i] * (p[i][0] - q[i][0] + p[i][1] - q[i][1]) >= 0 and sv[i] * (p[i][1] - q[i][1]) >= 0 for i in (0, 1))
            if ge and (j < k or not le): dom = True; break
        if not dom: keep.append(k)
    return [(k, (pts[k][0][0] + pts[k][0][1] * n0) * sv[0] * absd[0] + (pts[k][1][0] + pts[k][1][1] * n0) * sv[1] * absd[1]) for k in keep]

def inequalities(Ls, up, key):
    """key = (par, s1, s2, big) with s1 != s2 (par = decide (Odd t), t = m + 1, so T = m has parity not par).
    Yields (name, F, G, region) with G a list of (name, poly)."""
    par, g1, g2, big = key
    assert g1 != g2
    todd = not par
    sg = (1 if g1 else -1, 1 if g2 else -1)
    NONC = sorted(set(l for i, l in enumerate(Ls) if i not in (6, 7)))
    def setup(f):
        one, b, c, z = f['one'], f['b'], f['c'], f['z']
        sf, s1, s2 = (kpoly(p, b, c, z - 1, one) for p in up)
        absd = (-sg[0] * s1, -sg[1] * s2)
        Mx, mn = (absd[1], absd[0]) if big else (absd[0], absd[1])
        pcs = [('abs1', absd[0]), ('abs2', absd[1]), ('big', Mx - mn)]
        Pn = absd[0] if sg[0] < 0 else absd[1]
        Pq = absd[0] if sg[0] > 0 else absd[1]
        return sf, absd, pcs, Pn, Pq, Mx, mn
    def stop_bound(it, Mx, mn, X, Z, prev_even):
        if len(it) == 2: return it[1]
        l, gabs, lin, fs = it
        bi = 1 if big else 0
        larger = (fs[bi] > 0) if prev_even else (fs[bi] < 0)
        return lin + gabs * piece(Mx, mn, X, Z, larger)
    out = []
    # stop on L - 2 (tau = t): odd T in U, even T in the slice tau = 1
    if todd:
        f = region_U(True)
        sf, absd, pcs, Pn, Pq, Mx, mn = setup(f)
        for it in stop_items(NONC, f['a'], sg, absd, None, None, None, f['one']):
            Cv = stop_bound(it, Mx, mn, f['Xp'], 2 * f['Pp'] - 1 - f['Xp'], False)
            out.append((('L2', it[0]), sf - Cv, f['G'] + pcs + [('S0-1', f['S0'] - 1)], 'U'))
    else:
        f = region_D(False, True, 'tau1')
        sf, absd, pcs, Pn, Pq, Mx, mn = setup(f)
        for it in stop_items(NONC, f['a'], sg, absd, None, None, None, f['one']):
            Cv = stop_bound(it, Mx, mn, f['Xp'], 2 * f['Pp'] - 1 - f['Xp'], True)
            out.append((('L2', it[0]), sf - Cv, f['G'] + pcs, 'D1'))
    # stop on 0
    f = region_U(todd)
    sf, absd, pcs, Pn, Pq, Mx, mn = setup(f)
    s0 = 1 if todd else -1                     # (-1)^t, t = T + 1
    Lam0 = 1 + f['S0'] + f['S1']
    for k, term in h0_items(f['n0'], (s0 * sg[0], s0 * sg[1]), absd, f['one']):
        Cv = (f['a'] + 1) * (Lam0 * term + f['Spar'] * Pq + f['Soth'] * Pn) + f['a'] * Pn
        out.append((('0', k), sf - Cv, f['G'] + pcs + [('S0-1', f['S0'] - 1)], 'U'))
    # stops 1 <= tau <= T
    for tauodd in (False, True):
        slices = [None] if (todd, tauodd) != (False, True) else ['tau1', 'tau3']
        for sl in slices:
            f = region_D(todd, tauodd, sl)
            sf, absd, pcs, Pn, Pq, Mx, mn = setup(f)
            st = -1 if tauodd == todd else 1        # (-1)^(t - tau)
            se = (st * sg[0], st * sg[1])
            Zm1 = 2 * f['Pim1'] - 1 - f['Xm1']
            for it in stop_items(NONC, f['nu'], se, absd, None, None, None, f['one']):
                l = it[0]
                if sl == 'tau1':
                    if len(it) == 2:
                        terms = [(None, it[1])]
                    else:
                        _, gabs, lin, fs = it
                        terms = [(k, lin + gabs * hv) for k, hv in h0_items(f['n0'], fs, absd, f['one'])]
                else:
                    terms = [(None, stop_bound(it, Mx, mn, f['Xm1'], Zm1, tauodd))]
                for k, term in terms:
                    Cv = (f['a'] + 1) * (f['Lam'] * term + f['E1'] * Pq + f['E2'] * Pn) + f['a'] * Pn
                    out.append((('tau', tauodd, sl, l, k), sf - Cv, f['G'] + pcs, 'D' + (sl or 'g')))
    return out

def todict(p):
    return {tuple(m): Fraction(int(c.numer()), int(c.denom())) for m, c in zip(p.monoms(), p.coeffs())}

def certify(F, G, nv):
    Fd = todict(F)
    if all(v >= 0 for v in Fd.values()): return dict(D=1, cert=[])
    mons = [tuple(0 for _ in range(nv))] + [tuple(1 if j == i else 0 for j in range(nv)) for i in range(nv)]
    cols = []
    for gi, (nm, g) in enumerate(G):
        gd = todict(g)
        for mi, mo in enumerate(mons):
            cols.append((gi, mi, {tuple(x + y for x, y in zip(k, mo)): v for k, v in gd.items()}))
    keys = set(Fd)
    for _, _, col in cols: keys |= set(col)
    keys = sorted(keys); idx = {k: i for i, k in enumerate(keys)}
    Am = np.zeros((len(keys), len(cols)))
    for j, (_, _, col) in enumerate(cols):
        for k, v in col.items(): Am[idx[k], j] = float(v)
    bv = np.array([float(Fd.get(k, 0)) for k in keys])
    r = linprog(np.ones(len(cols)), A_ub=Am, b_ub=bv, bounds=(0, None), method='highs')
    if r.status != 0: return dict(D=0, cert=None, why='lp')
    for den in (1, 2, 4, 8, 12, 24, 60, 120, 840, 10 ** 4, 10 ** 6, 10 ** 8):
        lam = {}
        for (gi, mi, col), x in zip(cols, r.x):
            if x > 1e-12:
                q = Fraction(x).limit_denominator(den)
                if q > 0: lam[(gi, mi)] = q
        R = dict(Fd)
        for (gi, mi), q in lam.items():
            for k, v in cols[gi * len(mons) + mi][2].items(): R[k] = R.get(k, 0) - q * v
        if all(v >= 0 for v in R.values()):
            from math import lcm
            D = 1
            for q in lam.values(): D = lcm(D, q.denominator)
            cert = {}
            for (gi, mi), q in lam.items(): cert.setdefault(gi, []).append([int(q * D), mi])
            return dict(D=D, cert=sorted([gi, sorted(v, key=lambda t: t[1])] for gi, v in cert.items()))
    # exact solve on the active set: tight rows, positive columns (free columns fixed at their rounded value)
    import sympy as sp
    J = [j for j, x in enumerate(r.x) if x > 1e-10]
    res = bv - Am[:, J] @ r.x[J]
    I = [i for i in range(len(keys)) if abs(res[i]) < 1e-7 and any(abs(Am[i, j]) > 0 for j in J)]
    M = sp.Matrix([[sp.Rational(Fraction(Am[i, j]).limit_denominator(10 ** 9)) for j in J] + [sp.Rational(Fraction(bv[i]).limit_denominator(10 ** 9))] for i in I])
    sol = sp.Matrix(M[:, :len(J)]).gauss_jordan_solve(M[:, len(J)])
    xs, params = sol
    guess = {p: sp.Rational(Fraction(float(r.x[J[k]])).limit_denominator(1000)) for k, p in enumerate(params)} if params.shape[0] else {}
    if params.shape[0]:
        # parameters: set to the rounded LP values of the matching columns (best effort)
        free = list(params)
        vals = {}
        expr = xs
        for p in free:
            vals[p] = 0
        for k in range(len(J)):
            e = expr[k]
            if len(e.free_symbols) == 1 and e == list(e.free_symbols)[0]:
                vals[e] = sp.Rational(Fraction(float(r.x[J[k]])).limit_denominator(1000))
        xs = expr.subs(vals)
    lam = {}
    for k, j in enumerate(J):
        q = Fraction(int(sp.numer(xs[k])), int(sp.denom(xs[k])))
        if q < 0: return dict(D=0, cert=None, why='recon')
        if q > 0: lam[(cols[j][0], cols[j][1])] = q
    R = dict(Fd)
    for (gi, mi), q in lam.items():
        for k, v in cols[gi * len(mons) + mi][2].items(): R[k] = R.get(k, 0) - q * v
    if all(v >= 0 for v in R.values()):
        from math import lcm
        D = 1
        for q in lam.values(): D = lcm(D, q.denominator)
        cert = {}
        for (gi, mi), q in lam.items(): cert.setdefault(gi, []).append([int(q * D), mi])
        return dict(D=D, cert=sorted([gi, sorted(v, key=lambda t: t[1])] for gi, v in cert.items()))
    return dict(D=0, cert=None, why='recon')

FAILKEYS = None
if __name__ == '__main__':
    repo, out = sys.argv[1], sys.argv[2]
    us = [int(x) for x in sys.argv[3:]]
    R_ = leandata.Repo(repo); Ls = letters(repo)
    CASES = [(p, s1, s2, bg) for p in (False, True) for s1 in (True, False) for s2 in (True, False) for bg in (True, False)]
    rest = json.load(open(os.path.join(repo, 'certs', 'ulowm_rest50.json')))
    CASES16 = [(False, True, True, True), (False, True, True, False), (False, True, False, True), (False, True, False, False),
               (False, False, True, True), (False, False, True, False), (False, False, False, True), (False, False, False, False),
               (True, True, True, True), (True, True, True, False), (True, True, False, True), (True, True, False, False),
               (True, False, True, True), (True, False, True, False), (True, False, False, True), (True, False, False, False)]
    res = json.load(open(out)) if os.path.exists(out) else {}
    for u in us:
        keys = [CASES16[i] for i, c in enumerate(rest[str(u)]['cases']) if c.get('cert') is None]
        t0 = time.time(); rec = res.get(str(u), {})
        if os.environ.get('ONLYBAD'):
            keys = [k for k in keys if repr(k) not in rec or any(x['cert'] is None for x in rec[repr(k)])]
        up = R_.upart(u)
        for key in keys:
            items = inequalities(Ls, up, key)
            certs = []
            for name, F, G, reg in items:
                nv = 7 if reg == 'U' else 10
                r = certify(F, G, nv)
                certs.append(dict(name=repr(name), reg=reg, **r))
            rec[repr(key)] = certs
            nbad = sum(1 for x in certs if x['cert'] is None)
            print(u, key, len(certs), 'bad', nbad, [x['name'] for x in certs if x['cert'] is None][:4], round(time.time() - t0, 1), flush=True)
        res[str(u)] = rec
        json.dump(res, open(out, 'w'))
