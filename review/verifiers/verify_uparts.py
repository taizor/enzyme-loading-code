"""v2.21: (C1) for the U parts of the words rising at L - 2 (cut T = L - 3), Proposition S91 (U part), independently of
code/ (notes/U_PARTS.md).

    python3 review/verifiers/verify_uparts.py

(C1) for a U part v = (s_f, s_U): F(v) = s_f - h_T(-s_U) >= 0 for W >= W*, h_T the support function of the U ratios at the cut.

DIAG    h_t(+-(1, 1)) <= Pi_t - 1 for every t: base from the nine first-letter points H_0 (database), step from the recursion
        of Lemma S64 (both terms increase in p, q; the bound is kept when Pi_t >= 2).
REGION  the region variables (lib/uparts.py) for every length: X_T = Pi_T + S0, Z_T = n_0 Pi_{1..T} + S1, Pi_{1..T} = 1 + S0 + S1,
        d_{t+1} = S0_t + [t even] (induction steps, both parities); beta_{L-1}, delta_{L-1}, beta_{L-2} from the rule of
        Theorem 25 (symbolic); beta_0 and the last forms of both parities from the parity-sum grouping (symbolic tail parts);
        cross-check on explicit paths against lib/domains.rule and lib/h1.Path.forms (not counted as proof).
PIECES  the piece bounds of lib/uparts.pieces equal the statements of PREM-SIDED and of sublinearity with DIAG (identity in
        d_1, d_2); cross-check against the exact h_t on explicit paths (not counted as proof).
CERT    every distinct U part of the class (rise generators x single letters x last generators, from the database) passes:
        'crude' (s_f - X' (|s_1| + |s_2|) >= 0 on z >= beta_{L-1}), or, for both parities of T and each of the 8 pieces of
        lib/uparts.pieces, F - bound - sum q_k g_k has nonnegative coefficients with rational q_k >= 0 and g_k = (constraint)
        x (monomial), on the base domain or on the 27 subdomains a, b, c in {1, 2, >= 3}
        (certificates/u_parts_cert.json.gz; the LP of explore/v221/u_cert.py is only the search).
COUPLED every part without certificate ('open') has an explicit witness: a path and a rational W above the largest root of the
        rule and last forms of Theorem 25 where the exact F (recursion of Lemma S64 with H_0) is < 0. These are the coupled
        parts of P113_bad (no certificate of (C1) exists for them); none is counted as certified.
Writes review/out/ledger_uparts.json.
"""
import gzip, hashlib, itertools, json, math, os, random, sys, time
from fractions import Fraction as Fr
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import core_d as K
import domains
import h1
import uparts as U

t00 = time.time()
led = []
n, W = K.n, K.W
db = K.load_db()
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
a, b, c = U.a, U.b, U.c
CERT = os.path.join(R_, 'certificates', 'u_parts_cert.json.gz')


def nnp(e, vars_):
    e = sp.expand(e)
    return e == 0 or all(x >= 0 for x in sp.Poly(e, *vars_).coeffs())


# ---------------------------------------------------------------- DIAG
H0 = []
for r in db['types']['first']:
    E = K.s53(r)
    v = [sp.expand(E.get(('001001', c_), 0)) for c_ in K.L1]
    if v[0] == 1:
        H0.append((v[1], v[2]))
check(len(H0) == 9, 'DIAG: nine first-letter points')
A0 = sp.Symbol('A0', nonnegative=True)
for s in (1, -1):
    vals = [sp.expand(s * (y1 + y2)).subs(n, 1 + A0) for y1, y2 in H0]
    check(all(nnp(1 + A0 - v_, (A0,)) for v_ in vals), f'DIAG base: h_0({s}(1, 1)) <= n_0 = Pi_0 - 1')
nN, PP = sp.symbols('nN PP', nonnegative=True)                     # n = 1 + nN, Pi = 2 + PP
nv, Piv = 1 + nN, 2 + PP
for u in ((1, 1), (-1, -1)):
    mp = nv + 1 if u[0] > 0 else -nv                                 # max_j (n + [u_j > 0]) u_j
    mq = -nv if u[0] > 0 else nv + 1                                 # max_j (n + [-u_j > 0]) (-u_j)
    bnd = Piv - 1                                                    # p, q <= Pi - 1; both terms increase in p and q
    terms = [nv * bnd + mp, (nv + 1) * bnd - nv * min(u), nv * bnd + mq, (nv + 1) * bnd + nv * max(u)]
    for tm in terms:
        check(nnp((nv + 1) * Piv - 1 - tm, (nN, PP)), f'DIAG step: {tm} <= Pi\' - 1 for u = {u}')
for ex in ((2, 1, 3), (1, 1, 1, 1), (3, 1, 2, 2, 1)):           # explicit cross-check (not counted as proof)
    for u in ((1, 1), (-1, -1)):
        p = max(sp.expand(y1 * u[0] + y2 * u[1]).subs(n, ex[0]) for y1, y2 in H0)
        q = max(sp.expand(-(y1 * u[0] + y2 * u[1])).subs(n, ex[0]) for y1, y2 in H0)
        Pi = ex[0] + 1
        for nn_ in ex[1:]:
            mp_ = max((nn_ + (1 if u[j] > 0 else 0)) * u[j] for j in (0, 1))
            mq_ = max((nn_ + (1 if -u[j] > 0 else 0)) * (-u[j]) for j in (0, 1))
            p, q = max(nn_ * p + mp_, (nn_ + 1) * q - nn_ * min(u)), max(nn_ * q + mq_, (nn_ + 1) * p + nn_ * max(u))
            Pi *= nn_ + 1
        check(p <= Pi - 1, f'DIAG cross-check {ex} {u}')
led.append(dict(id='U-DIAG', status='ANALYTIC_PROOF', what='h_t(+-(1, 1)) <= Pi_t - 1 for every t (base H_0, step Lemma S64)'))
print(f'DIAG ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- REGION
nt, Xo, Zo, Po, So0, So1, Pi1, do = sp.symbols('nt Xo Zo Po So0 So1 Pi1 do')   # tier t letter, values at t - 1
n0s = sp.Symbol('n0s')
for todd in (0, 1):                     # parity of the new tier t >= 1
    Xn = (nt + 1) * Xo + (nt if todd else 0)
    Zn = (nt + 1) * Zo + (0 if todd else nt)
    Pn, Pi1n = (nt + 1) * Po, (nt + 1) * Pi1
    S0n = (nt + 1) * So0 + (nt if todd else 0)
    S1n = (nt + 1) * So1 + (0 if todd else nt)
    hyp = {Xo: Po + So0, Zo: n0s * Pi1 + So1, Pi1: 1 + So0 + So1}
    check(sp.expand((Xn - Pn - S0n).subs(hyp)) == 0, 'REGION: X_t = Pi_t + S0_t (step)')
    check(sp.expand((Zn - n0s * Pi1n - S1n).subs(hyp).subs(Pi1, 1 + So0 + So1)) == 0, 'REGION: Z_t = n_0 Pi_{1..t} + S1_t (step)')
    check(sp.expand((Pi1n - 1 - S0n - S1n).subs(Pi1, 1 + So0 + So1)) == 0, 'REGION: Pi_{1..t} = 1 + S0_t + S1_t (step)')
    # d_{t+1} = (n_t + 1) d_t + (-1)^t, with d_t = S0_{t-1} + [t - 1 even] = S0_{t-1} + [t odd]
    dn = (nt + 1) * (So0 + (1 if todd else 0)) + (-1 if todd else 1)
    check(sp.expand(dn - (S0n + (0 if todd else 1))) == 0, 'REGION: d_{t+1} = S0_t + [t even] (step)')
# base t = 0: X_0 = n_0 + 1 = Pi_0, Z_0 = n_0 = n_0 Pi_{1..0}, S0 = S1 = 0, d_1 = 1 = S0_0 + 1
# rule forms at i = L - 1, L - 2 (domains.rule: beta_i = n_i (c_i M (n_L + 2) + 2 d_i P) + S, c_i = Pi_{i-1} - d_i,
# M = pr(i + 1, L - 1), P = pr(i + 1, L), delta_i = (2 n_i Pi_{i-1} + 1) M - 1); Pi_{L-3} = Pi', d_{L-2} = S0 + [T even]
av, bv, cv = 1 + U.A, 1 + U.B, 1 + U.C
Ap, Bp, Cp, N0p, S0p, S1p = sp.symbols('Ap Bp Cp N0p S0p S1p', nonnegative=True)
asy, bsy, csy, n0sy = 1 + Ap, 1 + Bp, 1 + Cp, 1 + N0p
Pis = 1 + S0p + S1p
Pps = (n0sy + 1) * Pis


def fl2sp(p):
    gens = (Ap, Bp, Cp, N0p, S0p, S1p, sp.Symbol('wp'))
    return sp.expand(sum(sp.Rational(int(co.p), int(co.q)) * sp.Mul(*[g ** e for g, e in zip(gens, m)]) for m, co in zip(p.monoms(), p.coeffs())))


for todd in (0, 1):
    f = U.forms(av, bv, cv, todd)
    d2 = S0p + (0 if todd else 1)
    d1 = (asy + 1) * d2 + (1 if todd else -1)                       # (-1)^{L-2}, L - 2 = T + 1
    b2 = asy * ((Pps - d2) * (bsy + 1) * (csy + 2) + 2 * d2 * (bsy + 1) * (csy + 1)) + bsy * (csy + 1)
    b1 = bsy * (((asy + 1) * Pps - d1) * 1 * (csy + 2) + 2 * d1 * (csy + 1))
    de1 = (2 * bsy * (asy + 1) * Pps + 1) * 1 - 1
    check(sp.expand(fl2sp(f['beta']['L-2']) - b2) == 0, f'REGION: beta_(L-2) (parity {todd})')
    check(sp.expand(fl2sp(f['beta']['L-1']) - b1) == 0, f'REGION: beta_(L-1) (parity {todd})')
    check(sp.expand(fl2sp(f['dL1']) - de1) == 0, f'REGION: delta_(L-1) (parity {todd})')
    # beta_0: n_0 (1 * M (c + 2)) + S, M = Pi_{1..L-1} = Pi (a + 1)(b + 1); S = sum_{j=1}^{L-1} n_j pr(j + 1, L or L - 1)
    # (L when j = L - 1 mod 2): prefix j <= T grouped by parity (j = T mod 2 gets (c + 1)), then j = L - 2, L - 1
    Spar, Soth = (S0p, S1p) if todd else (S1p, S0p)
    Sfull = (asy + 1) * (bsy + 1) * ((csy + 1) * Spar + Soth) + asy * (bsy + 1) + bsy * (csy + 1)
    check(sp.expand(fl2sp(f['beta']['0']) - (n0sy * Pis * (asy + 1) * (bsy + 1) * (csy + 2) + Sfull)) == 0, f'REGION: beta_0 (parity {todd})')
    Zps = n0sy * Pis + S1p
    if todd:   # odd T: beta_L = n_0 pr(1, L) + c (2 E_1 + 1) + sum_{even j in [2, L-2]} n_j pr(j + 1, L), delta_L = sum_{even k} n_k pr(k + 1, L - 1)
        E1 = (asy + 1) * (bsy + 1) * S0p + bsy
        bL = n0sy * Pis * (asy + 1) * (bsy + 1) * (csy + 1) + csy * (2 * E1 + 1) + (asy + 1) * (bsy + 1) * (csy + 1) * S1p + asy * (bsy + 1) * (csy + 1)
        dL = n0sy * Pis * (asy + 1) * (bsy + 1) + (asy + 1) * (bsy + 1) * S1p + asy * (bsy + 1)
    else:      # even T: main form beta_L = c X_{L-1}... = c (b + 1) X + Z + c with X = (a + 1) X' + a, Z = (a + 1) Z' (S90)
        Xs = (asy + 1) * (Pps + S0p) + asy
        Zs = (asy + 1) * Zps
        bL = csy * (bsy + 1) * Xs + Zs + csy
        dL = bL - (Zs * csy * (bsy - 1) + 2 * bsy * csy * (Xs - (asy + 1) * Pps) + bsy * csy)
    check(sp.expand(fl2sp(f['beta']['L']) - bL) == 0 and sp.expand(fl2sp(f['beta']['L'] - f['bmd']) - dL) == 0, f'REGION: last form (parity {todd})')
    zz_ = f['beta']['L-1'] + U.w                                     # the constraints G >= 0 (W >= W*): Theorem 25 forms only
    Gx = [zz_ * zz_ - f['beta']['L-1'] * (zz_ + 1) + f['dL1'], zz_ * zz_ - f['beta']['L'] * zz_ - f['bmd']]
    for k_ in ('L-2', '0', 'L'):
        Gx += [zz_ - f['beta'][k_], U.w * (zz_ - f['beta'][k_]), zz_ * (zz_ - f['beta'][k_])]
    check(f['z'] == zz_ and len(f['G']) == len(Gx) and all(g1 == g2 for g1, g2 in zip(f['G'], Gx)), f'REGION: constraints G (parity {todd})')
# explicit cross-check against domains.rule and h1.Path.forms (Theorem 25 forms); not counted as proof
rnd = random.Random(5)
nx = 0
for _ in range(200):
    L = rnd.randint(3, 9)
    ns = [rnd.randint(1, 4) for _ in range(L + 1)]
    T = L - 3
    pr = lambda i, j: domains.pr(ns, i, j)
    s0 = sum(ns[j] * pr(j + 1, T) for j in range(1, T + 1) if j % 2 == 1)
    s1 = sum(ns[j] * pr(j + 1, T) for j in range(1, T + 1) if j % 2 == 0)
    pt = [ns[L - 2] - 1, ns[L - 1] - 1, ns[L] - 1, ns[0] - 1, s0, s1, 0]
    ev = lambda p: sum(co * math.prod(x ** e for x, e in zip(pt, m)) for m, co in zip(p.monoms(), p.coeffs()))
    f = U.forms(av, bv, cv, T % 2)
    rl = domains.rule(ns)
    be, de = h1.Path([('t', x - 1) for x in ns]).forms()['L']
    check(ev(f['beta']['L-1']) == rl[L - 1][0] and ev(f['beta']['L-2']) == rl[L - 2][0] and ev(f['beta']['0']) == rl[0][0]
          and ev(f['dL1']) == rl[L - 1][1] and ev(f['beta']['L']) == int(be) and ev(f['beta']['L'] - f['bmd']) == int(de),
          f'REGION cross-check {ns}')
    nx += 1
led.append(dict(id='U-REGION', status='ANALYTIC_PROOF', what=f'region variables and the forms beta_(L-1), delta_(L-1), beta_(L-2), beta_0, last forms (both parities) for every length; cross-check on {nx} paths'))
print(f'REGION ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- PIECES
# the bounds of lib/uparts.pieces = the statement of PREM-SIDED (mixed signs) and of sublinearity with U-DIAG (one sign),
# written again here: larger side = side of the positive component (mixed: of the larger modulus) or of the positive sign at
# even t, the other at odd t. The formulas are linear in (d_1, d_2), so the check with placeholders d_1 = A, d_2 = B (absent
# from X', Z', Pi') is an identity for every direction.


def stmt_bound(s1, s2, big, d1, d2, X, Z, Pi, par):
    Mx, mn = (s1 * d1, s2 * d2) if big == 0 else (s2 * d2, s1 * d1)
    if s1 != s2:
        pos = (s1 if big == 0 else s2) > 0
        larger = pos if par == 0 else (not pos)
        return X * Mx + Z * mn if larger else (X - 1) * Mx + (Z + 1) * mn
    larger = (s1 > 0) if par == 0 else (s1 < 0)
    return (Mx - mn) * (X if larger else X - 1) + mn * (Pi - 1)


for todd in (0, 1):
    f = U.forms(1 + U.A, 1 + U.B, 1 + U.C, todd)
    pcs = U.pieces(U.A, U.B, f['Xp'], f['Zp'], f['Pp'], todd)
    check(len(pcs) == 8, 'PIECES: 8 pieces')
    want = [(s1, s2, big) for s1 in (1, -1) for s2 in (1, -1) for big in (0, 1)]
    for (nm, bnd, pc), (s1, s2, big) in zip(pcs, want):
        Mx, mn = (s1 * U.A, s2 * U.B) if big == 0 else (s2 * U.B, s1 * U.A)
        check(bnd == stmt_bound(s1, s2, big, U.A, U.B, f['Xp'], f['Zp'], f['Pp'], todd), f'PIECES: bound of piece {nm} (parity {todd})')
        check(len(pc) == 3 and pc[0] == s1 * U.A and pc[1] == s2 * U.B and pc[2] == Mx - mn, f'PIECES: constraints of piece {nm}')
for todd in (0, 1):                     # the crude test: z0 <= beta_{L-1} (both parities), X' the same, h <= X' (M + m)
    f = U.forms(1 + U.A, 1 + U.B, 1 + U.C, todd)
    z0, Xc = U.crude_z(1 + U.A, 1 + U.B, 1 + U.C)
    check(Xc == f['Xp'] and U.nonneg(f['z'] - z0) and (z0 - U.w).degrees()[6] == 0, f'PIECES: crude domain (parity {todd})')
# cross-check (not counted as proof): exact h_T (Lemma S64 recursion with H_0) <= the bound on explicit paths and directions
Hn0 = [(sp.lambdify(n, y1), sp.lambdify(n, y2)) for y1, y2 in H0]


def h_ex(ns, d):
    p = max(Fr(y1(ns[0])) * d[0] + Fr(y2(ns[0])) * d[1] for y1, y2 in Hn0)
    q = max(-(Fr(y1(ns[0])) * d[0] + Fr(y2(ns[0])) * d[1]) for y1, y2 in Hn0)
    for nn_ in ns[1:]:
        mp = max((nn_ + (1 if d[j] > 0 else 0)) * d[j] for j in (0, 1))
        mq = max((nn_ + (1 if -d[j] > 0 else 0)) * (-d[j]) for j in (0, 1))
        p, q = max(nn_ * p + mp, (nn_ + 1) * q - nn_ * min(d)), max(nn_ * q + mq, (nn_ + 1) * p + nn_ * max(d))
    return p


rnd = random.Random(7)
nb = 0
for _ in range(300):
    ns = [rnd.randint(1, 4) for _ in range(rnd.randint(1, 6))]
    Tt = len(ns) - 1
    X, Z, Pi = ns[0] + 1, ns[0], ns[0] + 1
    for t_, nn_ in enumerate(ns[1:], 1):
        X, Z, Pi = (nn_ + 1) * X + (nn_ if t_ % 2 else 0), (nn_ + 1) * Z + (0 if t_ % 2 else nn_), Pi * (nn_ + 1)
    for d in [(rnd.randint(-9, 9), rnd.randint(-9, 9)) for _ in range(6)] + [(1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (-1, -1), (2, -1), (-1, 2)]:
        s1 = 1 if d[0] >= 0 else -1
        s2 = 1 if d[1] >= 0 else -1
        big = 0 if abs(d[0]) >= abs(d[1]) else 1
        check(h_ex(ns, d) <= stmt_bound(s1, s2, big, d[0], d[1], X, Z, Pi, Tt % 2), f'PIECES cross-check: h_t <= bound at {ns} {d}')
        nb += 1
led.append(dict(id='U-PIECES', status='ANALYTIC_PROOF', what=f'the 8 piece bounds = PREM-SIDED (mixed) and sublinearity with U-DIAG (one sign); cross-check h_t <= bound at {nb} explicit (path, direction) pairs'))
print(f'PIECES ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- CERT
# the certificates are checked first (structure before the enumeration of the products, which comes last, COVERAGE)
cert = json.load(gzip.open(CERT, 'rt'))
syms_ = {'a': a, 'b': b, 'c': c, 'W': W}
Uc = {tuple(k.split('|')): (tuple(sp.sympify(x, locals=syms_) for x in k.split('|')), k[:50]) for k in cert}


def check_part(u, cv_):
    """True iff the certificate cv_ proves (C1) for the U part u"""
    if cv_ == 'crude':
        fa, fb, fc = 1 + U.A, 1 + U.B, 1 + U.C
        fz, Xp = U.crude_z(fa, fb, fc)
        sf, s1, s2 = (U.tofl(x, fa, fb, fc, fz - 1) for x in u)
        return U.nonneg(sf - Xp * (U.absp(s1) + U.absp(s2)))
    if not isinstance(cv_, dict):
        return False
    doms = U.subdomains()
    if cv_.get('dom') == 0:
        plan = [(doms[0], cv_['cert'])]
    elif cv_.get('dom') == 'split':
        if len(cv_['cert']) != 27:
            return False
        plan = list(zip(doms[1:], cv_['cert']))
    else:
        return False
    for (nm, fa, fb, fc), cpar in plan:
        if len(cpar) != 2:
            return False
        for todd in (0, 1):
            f = U.forms(fa, fb, fc, todd)
            sf, s1, s2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in u)
            pcs = U.pieces(-s1, -s2, f['Xp'], f['Zp'], f['Pp'], todd)
            if len(cpar[todd]) != len(pcs):
                return False
            for (pname, bnd, pc), mult in zip(pcs, cpar[todd]):
                gens = U.generators(f['G'], pc)
                if any(not (0 <= k < len(gens)) for k, _, _ in mult):
                    return False
                if not U.check_mult(sf - bnd, gens, [tuple(x) for x in mult]):
                    return False
    return True


stat = {}
openl = []
for i, (k, (u, src)) in enumerate(sorted(Uc.items())):
    cv_ = cert['|'.join(k)]
    if cv_ == 'open':
        openl.append((u, src))
        stat['open'] = stat.get('open', 0) + 1
        continue
    check(check_part(u, cv_), f'CERT: U part {src}')
    kind = 'crude' if cv_ == 'crude' else ('base' if cv_['dom'] == 0 else 'split')
    stat[kind] = stat.get(kind, 0) + 1
    if i % 5000 == 0:
        print(f'  {i} {stat} ({time.time() - t00:.0f}s)', flush=True)
ncert = len(Uc) - len(openl)
led.append(dict(id='U-CERT', status='ANALYTIC_PROOF', what=f'(C1) for {ncert} of the {len(Uc)} distinct U parts ({stat}); premises SIDED, U-DIAG, '
                'U-REGION, S113-WSTAR and the definition of W* (Q_k >= 0 above the largest root of each Theorem 25 form)'))
print(f'CERT {stat} ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- COUPLED
Hn = [(sp.lambdify(n, y1), sp.lambdify(n, y2)) for y1, y2 in H0]


def h_exact(ns, d):
    p = max(Fr(y1(ns[0])) * d[0] + Fr(y2(ns[0])) * d[1] for y1, y2 in Hn)
    q = max(-(Fr(y1(ns[0])) * d[0] + Fr(y2(ns[0])) * d[1]) for y1, y2 in Hn)
    for nn_ in ns[1:]:
        mp = max((nn_ + (1 if d[j] > 0 else 0)) * d[j] for j in (0, 1))
        mq = max((nn_ + (1 if -d[j] > 0 else 0)) * (-d[j]) for j in (0, 1))
        p, q = max(nn_ * p + mp, (nn_ + 1) * q - nn_ * min(d)), max(nn_ * q + mq, (nn_ + 1) * p + nn_ * max(d))
    return p


def above_roots(ns):
    """a rational z = W + 1 with Q(z) >= 0 and z >= beta/2 for every rule form and every last form ('L' and, for even T, the
    extra form 'L+1' of lib/h1) (z above each largest root)"""
    L = len(ns) - 1
    lf = h1.Path([('t', x - 1) for x in ns]).forms()
    fms = list(domains.rule(ns)) + [(int(lf[k][0]), int(lf[k][1])) for k in ('L', 'L+1') if k in lf]
    r = max((B_ + math.sqrt(B_ * B_ + 4 * (B_ - D_))) / 2 for B_, D_ in fms)
    z = Fr(math.ceil(r * 10 ** 6), 10 ** 6)
    check(all(z * z - B_ * z - (B_ - D_) >= 0 and 2 * z >= B_ for B_, D_ in fms), 'COUPLED: z above the largest roots')
    return z


wit = 0
rnd = random.Random(3)
for u, src in openl:
    found = None
    for _ in range(400):
        Lm3 = rnd.randint(0, 4)
        ns = [rnd.choice([1, 1, 2, 3]) for _ in range(Lm3 + 1)] + [rnd.choice([1, 1, 2, 3, 4]) for _ in range(3)]
        av_, bv_, cv_ = ns[-3:]
        z = above_roots(ns)
        Wv = z - 1
        Wr = sp.Rational(Wv.numerator, Wv.denominator)
        sf_, s1_, s2_ = (Fr(str(sp.expand(x.subs({a: av_, b: bv_, c: cv_, W: Wr})))) for x in u)
        Fv = sf_ - h_exact(ns[:Lm3 + 1], (-s1_, -s2_))
        if Fv < 0:
            found = (ns, Wv, Fv)
            break
    check(found is not None, f'COUPLED: no witness found for the open U part {src}')
    wit += 1
led.append(dict(id='U-COUPLED', status='ANALYTIC_PROOF', what=f'{wit} U parts have exact F < 0 at a W above every Theorem 25 root, the extra last form for even T included (explicit '
                'paths, Lemma S64 recursion): (C1) is false for them; they are the coupled parts of P113_bad and are not certified here'))
print(f'COUPLED {wit} witnesses ({time.time() - t00:.0f}s)', flush=True)
# ---------------------------------------------------------------- COVERAGE (enumeration of all products)
SL = K.singles(db)
Rs = dict(K.rises(db, set(gc['types']['mid']['generators'])))
Cl = dict(K.last_cols(db, set(gc['types']['last']['generators'])))
MG = set(gc['types']['mid']['generators'])
GEN1 = {nm for nm, v in SL.items() if v[5] in MG}                   # single letters that are generators of the letter cone
check(len(Rs) == 144 and len(Cl) == 33 and len(SL) == 37 and len(GEN1) == 24, 'letter sets: 144 rises, 33 last, 37 single (24 generators)')
V2 = {}
for ci, cvv in Cl.items():
    colv = sp.Matrix([sp.expand(e.subs(n, c)) for e in cvv])
    for nm, (g, a_, b_, M1, M2, rid) in SL.items():
        v2 = tuple((M2.subs(n, b) * colv).applyfunc(sp.expand))
        if any(e != 0 for e in v2):
            V2.setdefault(v2, []).append((ci, nm))
Up = {}
Ugen = set()
for v2, srcs in V2.items():
    vv = sp.Matrix(v2)
    fromgen = any(nm in GEN1 for ci, nm in srcs)
    for rid, M in Rs.items():
        t = (M.subs(n, a) * vv).applyfunc(sp.expand)
        if any(e != 0 for e in t[0:3]):
            k_ = tuple(str(e) for e in t[0:3])
            Up.setdefault(k_, (tuple(t[0:3]), (rid,) + srcs[0]))
            if fromgen:
                Ugen.add(k_)
print(f'CERT: {len(Up)} distinct U parts, {len(Ugen)} from the 24 generator single letters ({time.time() - t00:.0f}s)', flush=True)
check(len(Ugen) == 32866 and len(Up) - len(Ugen) == 2639, 'COVERAGE: 32,866 U parts from generator letters (the paper count), 2,639 only from the 13 other single letters')
led.append(dict(id='U-COVERAGE', status='ANALYTIC_PROOF', what=f'the {len(Up)} distinct U parts = {len(Ugen)} from rise generators x the 24 single generator letters x last '
                'generators (the construction and count of the paper, 32,866) + 2,639 that arise only from the 13 non-generator single letters; all are treated here'))
check(set(cert) == {'|'.join(k) for k in Up}, 'CERT: the certificate file covers exactly the U parts of the class')
check(len(Up) == 35505 and ncert == 35457 and wit == 48, f'counts {len(Up)} {ncert} {wit}')
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_uparts.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
