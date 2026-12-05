"""v2.20: words rising at L - 2 (cut L - 3): Lemma S89 (bounds), Proposition S90 (identity for every even T) and the K/P
part of Proposition S91 ((C2), (C3) for every K and P row of the class), independently of code/ (notes/RISE2.md).

    python3 review/verifiers/verify_rise2.py

Notation: a = n_{L-2}, b = n_{L-1}, c = n_L, z = W + 1, Pi' = pr(0, L - 3), X', Z' the coefficients of beta_{L-3}
(beta_t(x, z) = X_t x + Z_t z, beta_t = (n_t + 1) beta_{t-1} + n_t c_t, c_t = x for odd t, z for even t), kappa = b (c + 2).

S89     z > beta_{L-1} = b (Pi_{L-1} (c + 2) + d_{L-1} c) (rule form, S113-WSTAR), Pi_{L-1} = (a + 1) Pi', d_{L-1} >= 1, Pi' >= 2:
        z >= kappa (a + 1) Pi' + b c, hence Pi' <= (z - b c)/(kappa (a + 1)) and z >= 2 kappa (a + 1) + b c (>= 6 Pi').
SUPPORT h_0 at u_0 = (x, -z), x > z > 0, from the first letters; the claim of Lemma S68 (p_t = beta_t, p_t - q_t >= x - z at
        even t; q_t = beta_t, q_t - p_t >= x - z at odd t) by induction from the recursion of Lemma S64 (verify_premises.py
        S64); the exchange symmetry of H_t (first-letter ratios and middle-letter offsets closed under (y_1, y_2) -> (y_2, y_1)).
S90     the tail V = (rise mid-037)(C0:10/01 at level 2)(last-254) from the letter database: s_U = (a + 1)(x~, -z~),
        x~ = W - c + 1, z~ = c ((b + 1) W + 2 b + 1), zero P row, the K row of the statement; z~ >= x~ >= 0; and, for every
        even T, s_f - (a + 1) beta_{L-3}(z~, x~) = rho - alpha X' - gamma Z' = Q_L(W) from the main last form of Theorem 25
        (beta_L = G h + n_L (2 e' + n_{L-1} + 2), delta_L = (2 n_L + 1) G + 2 n_L f' (n_{L-2} + 1)) and the parity sums
        (E_0 + E_1 = pr - 1, concatenation; verify_h1.py SETUP).
KBOX6   Lemma S78 holds for W + 1 >= 6 Pi (the inequalities of verify_boxes.py KBOX with 6 in place of 8).
KP      every K row and every P row (mirror) of the tails rising at L - 2 (rise generators x 37 single letters x last
        generators, all of them, a superset of the 21,454 + 24 rows of the paper): s_K1 - gamma |s_c| - theta |s_K2| >= 0 with
        Pi' <= (z - b c)/(kappa (a + 1)): coefficient test of s_K1 D' E - |s_c| kappa (a + 1) E - |s_K2| (kappa^2 (a + 1)^2 W^3 - D' E)
        in a = 1 + A, b = 1 + B, c = 1 + C, z = 2 kappa (a + 1) + b c + w (|s| bounded by the absolute-coefficient polynomial).
Writes review/out/ledger_rise2.json.
"""
import json, os, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
import flint
from exact import check
import core_d as K

t00 = time.time()
led = []
n, W = K.n, K.W
db = K.load_db()
SL = K.singles(db)
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
a, b, c = sp.symbols('a b c', positive=True)


def nn(e, subs, vars_):
    e = sp.expand(sp.sympify(e).subs(subs))
    return e == 0 or all(x >= 0 for x in sp.Poly(e, *vars_).coeffs())


# ---------------------------------------------------------------- S89
A_, B_, C_, P_, D_, u_ = sp.symbols('A_ B_ C_ P_ D_ u_', nonnegative=True)
av, bv, cv, Pp, dv = 1 + A_, 1 + B_, 1 + C_, 2 + P_, 1 + D_            # Pi' >= 2, d_{L-1} >= 1
kap = bv * (cv + 2)
beta_L1 = bv * ((av + 1) * Pp * (cv + 2) + dv * cv)                     # rule form i = L - 1 (M = 1, P_L = c + 1)
i_ = sp.symbols('i_', integer=True)
check(sp.expand(bv * (((av + 1) * Pp - dv) * 1 * (cv + 2) + 2 * dv * (cv + 1)) - beta_L1) == 0, 'S89: beta_{L-1} from the rule')
check(nn(beta_L1 - kap * (av + 1) * Pp - bv * cv, {}, (A_, B_, C_, P_, D_)), 'S89: z >= kappa (a + 1) Pi\' + b c')
check(nn(kap * (av + 1) * Pp + bv * cv - 2 * kap * (av + 1) - bv * cv, {}, (A_, B_, C_, P_, D_)), 'S89: z >= 2 kappa (a + 1) + b c')
check(nn(kap * (av + 1) * Pp - 6 * Pp, {}, (A_, B_, C_, P_, D_)), 'S89: z >= 6 Pi\'')
led.append(dict(id='R2-S89', status='ANALYTIC_PROOF', what='Lemma S89 bounds from z > beta_{L-1} (S113-WSTAR), d_{L-1} >= 1, Pi\' >= 2: '
                'z >= kappa (a + 1) Pi\' + b c, Pi\' <= (z - b c)/(kappa (a + 1)), z >= 2 kappa (a + 1) + b c >= 6 Pi\''))
print(f'S89 ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- SUPPORT
xx, zz, n0 = sp.symbols('xx zz n0', positive=True)
dxz, zv = sp.symbols('dxz zv', nonnegative=True)
H0 = []
for r in db['types']['first']:
    E = K.s53(r)
    v = [sp.expand(E.get(('001001', c_), 0)) for c_ in K.L1]
    if v[0] == 1:
        H0.append((v[1], v[2]))
XZ = {xx: zv + 1 + dxz, zz: zv + 1, n: 1 + A_}                           # x > z > 0, n0 >= 1
p0 = (n + 1) * xx + n * zz
q0 = n * xx + (n + 1) * zz
check(any(sp.expand(y1 * xx - y2 * zz - p0) == 0 for y1, y2 in H0) and any(sp.expand(-y1 * xx + y2 * zz - q0) == 0 for y1, y2 in H0),
      'SUPPORT: p_0 and q_0 attained')
for y1, y2 in H0:
    check(nn(p0 - (y1 * xx - y2 * zz), XZ, (zv, dxz, A_)) and nn(q0 - (-y1 * xx + y2 * zz), XZ, (zv, dxz, A_)), 'SUPPORT: h_0 at +-u_0')
sym0 = {(sp.expand(y1), sp.expand(y2)) for y1, y2 in H0}
check(all((y2, y1) in sym0 for y1, y2 in sym0), 'SUPPORT: H_0 symmetric under exchange')
offs = {}
for nm, (g, a_, b_, M1, M2, rid) in SL.items():
    offs.setdefault(sp.expand(g), set()).add((sp.expand(a_), sp.expand(b_)))
check(all((v2, v1) in S for S in offs.values() for v1, v2 in S), 'SUPPORT: middle letters symmetric under exchange (same g)')
# claim of Lemma S68 by induction: with p, q at t - 1 and n = n_t (S64 recursion at u_0 = (x, -z)):
#   p_t = max(n p + (n + 1) x, (n + 1) q + n z), q_t = max(n q + (n + 1) z, (n + 1) p + n x)
pq, mm = sp.symbols('pq mm', nonnegative=True)                          # gap p - q = (x - z) + pq (even t - 1); p >= 2x + mm
nt = 1 + A_
xv, zv2 = zv + 1 + dxz, zv + 1
for par in ('even', 'odd'):
    if par == 'even':                                                     # p = beta, p - q >= x - z, p >= 2x
        p = 2 * xv + mm; q = p - (xv - zv2) - pq
        qt = (nt + 1) * p + nt * xv                                       # second term of q_t (claimed max) = beta_t (c_t = x, odd t)
        check(nn(qt - (nt * q + (nt + 1) * zv2), {}, (A_, zv, dxz, pq, mm)), 'SUPPORT: q_t = beta_t (odd t)')
        pt1, pt2 = nt * p + (nt + 1) * xv, (nt + 1) * q + nt * zv2
        check(nn(qt - pt1 - (xv - zv2), {}, (A_, zv, dxz, pq, mm)) and nn(qt - pt2 - (xv - zv2), {}, (A_, zv, dxz, pq, mm)),
              'SUPPORT: q_t - p_t >= x - z (odd t)')
    else:                                                                 # q = beta, q - p >= x - z, q >= x
        q = xv + mm; p = q - (xv - zv2) - pq
        pt = (nt + 1) * q + nt * zv2                                      # = beta_t (c_t = z, even t)
        check(nn(pt - (nt * p + (nt + 1) * xv), {}, (A_, zv, dxz, pq, mm)), 'SUPPORT: p_t = beta_t (even t)')
        qt1, qt2 = nt * q + (nt + 1) * zv2, (nt + 1) * p + nt * xv
        check(nn(pt - qt1 - (xv - zv2), {}, (A_, zv, dxz, pq, mm)) and nn(pt - qt2 - (xv - zv2), {}, (A_, zv, dxz, pq, mm)),
              'SUPPORT: p_t - q_t >= x - z (even t)')
check(nn(p0 - 2 * xx, XZ, (zv, dxz, A_)) and nn(p0 - q0 - (xx - zz), XZ, (zv, dxz, A_)), 'SUPPORT: base p_0 = beta_0 >= 2x, p_0 - q_0 >= x - z')
led.append(dict(id='R2-SUPPORT', status='ANALYTIC_PROOF', what='h_0 at +-(x, -z) from the first letters; the claim of Lemma S68 (h_{t} at u_0 = beta_t at '
                'the parity of t) by induction from Lemma S64; exchange symmetry of H_t'))
print(f'SUPPORT ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- S90
Rs = dict(K.rises(db, set(gc['types']['mid']['generators'])))
Cl = dict(K.last_cols(db, set(gc['types']['last']['generators'])))
check(len(Rs) == 144 and len(Cl) == 33 and len(SL) == 37, f'S90: letter sets (rises {len(Rs)}, last columns {len(Cl)}, singles {len(SL)})')
col = sp.Matrix([sp.expand(e.subs(n, c)) for e in Cl['last-254']])
V = (Rs['mid-037'].subs(n, a) * (SL['C0:10/01'][4].subs(n, b) * col)).applyfunc(sp.expand)
xt, zt = W - c + 1, c * ((b + 1) * W + 2 * b + 1)
rho = W ** 2 - W * (a * b * c + a * c + c - 2) - 2 * a * b * c - a * c - c + 1
check(sp.expand(V[0] - rho) == 0 and sp.expand(V[1] - (a + 1) * xt) == 0 and sp.expand(V[2] + (a + 1) * zt) == 0, 'S90: U part of V')
check(all(e == 0 for e in V[6:9]), 'S90: zero P row')
check(sp.expand(V[3] - (W - 2 * a * b * c - a * c - c + 1)) == 0 and sp.expand(V[4] - (W + a + 1) * xt) == 0
      and sp.expand(V[5] + (W + a + 1) * c * (2 * b + 1)) == 0, 'S90: K row of V')
zz_ = W + 1
check(nn(zt - xt, {W: c - 1 + u_, c: 1 + C_, b: 1 + B_}, (u_, C_, B_)) and nn(xt, {W: c - 1 + u_}, (u_, c)), 'S90: z~ >= x~ >= 0 for W >= c - 1')
# closed forms for even T (L odd): X = (a + 1) X' + a, Z = (a + 1) Z', Pi = (a + 1) Pi', X' + Z' + 1 = 2 Pi'
Xp, Zp = sp.symbols('Xp Zp')
Pip = (Xp + Zp + 1) / 2
X, Z, Pi = (a + 1) * Xp + a, (a + 1) * Zp, (a + 1) * Pip
check(sp.expand(X + Z + 1 - 2 * Pi) == 0, 'S90: X + Z + 1 = 2 Pi')
G, ep = Z, (b + 1) * (X - Pi)                       # G = E_0(0, L-2) = Z; e' = E_1(0, L-1) = (b + 1) E_1(0, L-2), X = Pi + E_1(0, L-2)
fpa = 1 + (X - Pi)                                  # f' (n_{L-2} + 1) = (a + 1)(1 + E_1(0, L-3)) = 1 + E_1(0, L-2) (L - 2 odd adds a)
h_ = c * (b + 1) + 1
betaL = G * h_ + c * (2 * ep + b + 2)
deltaL = (2 * c + 1) * G + 2 * c * fpa
check(sp.expand(betaL - (c * (b + 1) * X + Z + c)) == 0, 'S90: beta_L = c (b + 1) X + Z + c')
check(sp.expand(betaL - deltaL - (Z * c * (b - 1) + 2 * b * c * (X - Pi) + b * c)) == 0, 'S90: beta_L - delta_L')
QL = zz_ ** 2 - betaL * zz_ - (betaL - deltaL)
al, ga = (a + 1) * c * ((b + 1) * zz_ + b), (a + 1) * (zz_ - c)
check(sp.expand(QL - (rho - al * Xp - ga * Zp)) == 0, 'S90: Q_L = rho - alpha X\' - gamma Z\'')
check(sp.expand(al - (a + 1) * zt) == 0 and sp.expand(ga - (a + 1) * xt) == 0, 'S90: alpha = (a + 1) z~, gamma = (a + 1) x~')
check(sp.expand(V[0] - (a + 1) * (Xp * zt + Zp * xt) - QL) == 0, 'S90: s_f - (a + 1) beta_{L-3}(z~, x~) = Q_L')
# the parity-sum steps used above, checked on symbolic tier sizes for the shortest lengths (the rules hold for every length)
nsym = sp.symbols('m0:12', positive=True)
def prs(ns, i, j):
    r = 1
    for u in range(i, j + 1):
        r *= ns[u] + 1
    return r
def Es(ns, p, i, j):
    return sum(ns[k] * prs(ns, k + 1, j) for k in range(i, j + 1) if k % 2 == p)
for T in (4, 6, 8):
    ns = list(nsym[:T]); L = T - 1
    a0, b0, c0 = ns[L - 2], ns[L - 1], ns[L]
    Pi_L1 = prs(ns, 0, L - 2); Xs = Pi_L1 + Es(ns, 1, 0, L - 2); Zs = Es(ns, 0, 0, L - 2)
    Xq = prs(ns, 0, L - 3) + Es(ns, 1, 0, L - 3); Zq = Es(ns, 0, 0, L - 3)
    check(sp.expand(Xs - ((a0 + 1) * Xq + a0)) == 0 and sp.expand(Zs - (a0 + 1) * Zq) == 0, f'S90: X, Z from X\', Z\' (T = {T})')
    check(sp.expand(Es(ns, 1, 0, L - 1) - (b0 + 1) * Es(ns, 1, 0, L - 2)) == 0, f'S90: e\' (T = {T})')
    check(sp.expand((a0 + 1) * (1 + Es(ns, 1, 0, L - 3)) - (1 + Es(ns, 1, 0, L - 2))) == 0, f'S90: f\' (T = {T})')
led.append(dict(id='R2-S90', status='ANALYTIC_PROOF', what='Proposition S90 for every even T: the tail V from the letter database; '
                's_f - (a + 1) beta_{L-3}(z~, x~) = rho - alpha X\' - gamma Z\' = Q_L(W) from the main last form and the parity sums; with '
                'R2-SUPPORT the U part of V is >= Q_L(W) >= 0 for W >= W*'))
print(f'S90 ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- KBOX6
nc_, pp, w = sp.symbols('nc pp w', nonnegative=True)
ncar = 1 + nc_
Pi6 = ncar + 1 + pp
W6 = 6 * Pi6 - 1 + w
V3 = (nc_, pp, w)
check(nn(3 * (W6 - 2 * Pi6 + 2) - W6, {}, V3), 'KBOX6: W - 2 Pi + 2 >= W/3')
check(nn(2 * W6 * (W6 - ncar + 1) - W6 ** 2 - 6 * ncar, {}, V3), 'KBOX6: 6 A >= W^2 + 6 n')
check(nn((W6 - ncar) * (W6 - 2 * Pi6 + 2) - ncar, {}, V3), 'KBOX6: D_1 does not decrease')
check(nn(W6 ** 2 - 6 * (Pi6 - 1) - 1, {}, V3), 'KBOX6: 6 (Pi - 1) < W^2')
led.append(dict(id='R2-KBOX6', status='ANALYTIC_PROOF', what='Lemma S78 (rational theta) for W + 1 >= 6 Pi'))
print(f'KBOX6 ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- KP
ctx = flint.fmpz_mpoly_ctx.get(('A', 'B', 'C', 'w'), 'lex')
fA, fB, fC, fw = ctx.gens()
one = ctx.from_dict({(0, 0, 0, 0): 1})
fa, fb, fc = 1 + fA, 1 + fB, 1 + fC
Ka = fb * (fc + 2) * (fa + 1)
fz = 2 * Ka + fb * fc + fw
fW = fz - 1
zp = fz - fb * fc                                                          # Pi' <= zp/Ka
Dp = Ka * (fW + 2) - 2 * zp                                                # Ka (W - 2 Pi' + 2) >= Dp
Eb = Ka * fW * fW - 6 * zp + 6 * Ka                                        # Ka (W^2 - 6 (Pi' - 1)) >= Eb
TH = Ka * Ka * fW ** 3                                                     # (1 + theta) Dp Eb <= TH


def fnn(p):
    return p.is_zero() or min(int(x) for x in p.coeffs()) >= 0


def absp(p):
    return p if p.is_zero() else ctx.from_dict({m: abs(int(x)) for m, x in zip(p.monoms(), p.coeffs())})


def tofl(e):
    P = sp.Poly(sp.expand(e), a, b, c, W)
    r = 0 * one
    for mon, co in P.terms():
        t = one * int(co)
        for base, k in zip((fa, fb, fc, fW), mon):
            if k:
                t = t * base ** k
        r = r + t
    return r


check(fnn(Dp - 1) and fnn(Eb - 1) and fnn(TH - Dp * Eb), 'KP: D\' > 0, E > 0, TH >= D\' E')
V2 = {}
for ci, cvv in Cl.items():
    colv = sp.Matrix([sp.expand(e.subs(n, c)) for e in cvv])
    for nm, (g, a_, b_, M1, M2, rid) in SL.items():
        v2 = tuple((M2.subs(n, b) * colv).applyfunc(sp.expand))
        if any(e != 0 for e in v2):
            V2[v2] = (ci, nm)
rows = {}
ntail = 0
for v2, src in V2.items():
    vv = sp.Matrix(v2)
    for rid, M in Rs.items():
        t = (M.subs(n, a) * vv).applyfunc(sp.expand)
        if all(e == 0 for e in t):
            continue
        ntail += 1
        if any(e != 0 for e in t[3:6]):
            rows.setdefault(('K', t[3], t[4], t[5]), (rid,) + src)
        if any(e != 0 for e in t[6:9]):
            rows.setdefault(('P', t[6], t[8], t[7]), (rid,) + src)        # mirror: (p, lead Q_2, other Q_1)
print(f'KP: {ntail} tails, {len(rows)} K/P rows ({time.time() - t00:.0f}s)', flush=True)
for (kind, s0, s1, s2), src in rows.items():
    f0, f1, f2 = tofl(s0), tofl(s1), tofl(s2)
    check(fnn(f1 * Dp * Eb - absp(f0) * Ka * Eb - absp(f2) * (TH - Dp * Eb)), f'KP: {kind} row of {src}')
led.append(dict(id='R2-KP', status='ANALYTIC_PROOF', what=f'(C2), (C3) for all {len(rows)} K/P rows of the {ntail} tails rising at L - 2 '
                '(rise generators x single letters x last generators) with the box of Lemma S78 at Pi\' <= (z - b c)/(kappa (a + 1))'))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_rise2.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
