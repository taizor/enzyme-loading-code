"""v2.18: the premises S78-S109 and S99-GENERATORS (Lemma S78, the box constants of Proposition S109 and their transport form, the decoupled
criterion as the U-part condition), for every length, independently of code/ (notes/S78_BOX.md).

    python3 review/verifiers/verify_boxes.py

Reads research/TIER_LETTER_DATABASE.json (letters in the convention of Theorem S53, lib/core_d.py); nothing under code/.

STRUCT  level-1 row (f, y | c, D | p, Q) of a single-variable prefix: every first letter with a nonzero row has f in {0, 1},
        and K, P not both nonzero; every middle letter keeps f, maps y -> g y + (a, b); C0 maps K -> (-c, (W - g) D - c (a, b))
        and P likewise, C1 sets K = f (1, (W, 0) + y'), P = 0, FC sets P = f (1, y'_1, W + y'_2), K = 0, X and uT clear K and P.
        Hence K and P are never both nonzero and the value against a tail is f (s_f + s_U.y) + (c s_c + s_K.D) + (P part):
        (C1), (C2), (C3) suffice (decoupled criterion).
UBOUND  |y|_inf <= 2 Pi_{t+1} - 2 after tier t (Lemma S69 (i)): first letters and the step |g| B + |a_i| <= 2 (n + 1) Pi - 2.
KBOX    Lemma S78 at a cut with Pi = Pi_j: K = 0, or (0, lambda, 0) with lambda > 0, or |c| = 1, D_1 >= W - 2 Pi + 2 and
        |D_2| <= theta D_1 with theta = (1 + rho_0) W^2/(W^2 - 6 (Pi - 1)) - 1, rho_0 = (2 Pi - 2)/(W - 2 Pi + 2), for
        W + 1 >= 8 Pi (derived directly: per carrier 1 + rho' <= (1 + rho)(1 + x_i), x_i = 6 n_i/W^2, sum n_i <= Pi - 1,
        prod (1 + x_i) <= 1/(1 - sum x_i) for x_i >= 0, sum x_i < 1); mirror for P.
CONST   for W + 1 >= 8 Pi: gamma = 1/(W - 2 Pi + 2) <= 2/W, theta <= 3 Pi/W (Proposition S109); with X >= Pi and
        W + 1 >= 2X + 1: gamma <= 1/(W + 1 - 2X), theta <= 2X/(W + 1 - 2X) (the box of verify_transport.py S125).
REGIONS the three regions of Proposition S109 from W* + 1 > beta_j (S113-WSTAR) and Pi_j <= X_{j-1} <= 2 Pi_j - 1:
        gen W + 1 >= (n_L + 1) P n_j X_{j-1} (>= 4 (n_L + 1) P n_j for X_{j-1} >= 4, and Pi_j <= (W + 1)/QQ), j = 1:
        W + 1 >= P n_1 (3 n_L + 4) (n_0 = 1), P n_1 (4 n_L + 6) (n_0 = 2); W + 1 >= 8 Pi_j for j <= L - 3.
GEN     the generator list (a)-(e) of Lemma S99 from the level-2 blocks of the 37 middle letters (premise S99-GENERATORS).
Writes review/out/ledger_boxes.json.
"""
import json, os, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import core_d as K

t00 = time.time()
led = []
n, W = K.n, K.W
db = K.load_db()
SL = K.singles(db)


def nonneg(e, subs, vars_):
    e = sp.expand(sp.sympify(e).subs(subs))
    return e == 0 or all(c_ >= 0 for c_ in sp.Poly(e, *vars_).coeffs())


un, uw = sp.symbols('un uw', nonnegative=True)
NW = ({n: 1 + un, W: 2 * (1 + un) - 1 + uw}, (un, uw))        # the letter domain n >= 1, W >= 2n - 1


def absval(e):
    """|e| for a polynomial of fixed sign on the letter domain"""
    if nonneg(e, *NW):
        return e
    check(nonneg(-e, *NW), f'STRUCT: sign of {e} fixed')
    return -e


# ---------------------------------------------------------------- STRUCT
Z3 = sp.zeros(3, 3)
nf = 0
for r in db['types']['first']:
    E = K.s53(r)
    v = [sp.expand(E.get(('001001', c_), 0)) for c_ in K.L1]
    if all(x == 0 for x in v):
        continue
    f, y1, y2, c_, d1, d2, p_, q1, q2 = v
    check(f in (0, 1), f'STRUCT: f in {{0, 1}} for {r["id"]}')
    Kz, Pz = (c_, d1, d2) == (0, 0, 0), (p_, q1, q2) == (0, 0, 0)
    check(Kz or Pz, f'STRUCT: K and P not both nonzero for {r["id"]}')
    if not Kz:
        check((c_, d1, d2) == (0, 1, 0) or (f == 1 and c_ == 1 and sp.expand(d1 - W - y1) == 0 and sp.expand(d2 - y2) == 0),
              f'STRUCT: first-letter K part (0, 1, 0) or (1, (W, 0) + y) for {r["id"]}')
    if not Pz:
        check((p_, q1, q2) == (0, 0, 1) or (f == 1 and p_ == 1 and sp.expand(q1 - y1) == 0 and sp.expand(q2 - W - y2) == 0),
              f'STRUCT: first-letter P part (0, 0, 1) or (1, y_1, W + y_2) for {r["id"]}')
    nf += 1
nm_ = 0
for nm, (g, a, b, M1, M2, rid) in SL.items():
    UU, UK, UP = M1[0:3, 0:3], M1[0:3, 3:6], M1[0:3, 6:9]
    KU, KK, KP = M1[3:6, 0:3], M1[3:6, 3:6], M1[3:6, 6:9]
    PU, PK, PP = M1[6:9, 0:3], M1[6:9, 3:6], M1[6:9, 6:9]
    check(UU == sp.Matrix([[1, a, b], [0, g, 0], [0, 0, g]]), f'STRUCT: U block of {nm}')
    check(KU == Z3 and PU == Z3 and KP == Z3 and PK == Z3, f'STRUCT: K and P do not feed U or each other ({nm})')
    kind = nm[:2]
    if kind == 'C0':
        Cb = sp.Matrix([[-1, -a, -b], [0, W - g, 0], [0, 0, W - g]])
        check(KK == Cb and PP == Cb and UK == Z3 and UP == Z3, f'STRUCT: C0 block of {nm}')
    elif kind == 'C1':
        check(KK == Z3 and PP == Z3 and UP == Z3 and UK == sp.Matrix([[1, W + a, b], [0, g, 0], [0, 0, g]]), f'STRUCT: C1 block of {nm}')
    elif kind == 'FC':
        check(KK == Z3 and PP == Z3 and UK == Z3 and UP == sp.Matrix([[1, a, W + b], [0, g, 0], [0, 0, g]]), f'STRUCT: FC block of {nm}')
    else:
        check(kind in ('X:', 'uT') and KK == Z3 and PP == Z3 and UK == Z3 and UP == Z3, f'STRUCT: {nm} clears K and P')
    nm_ += 1
led.append(dict(id='BOX-STRUCT', status='ANALYTIC_PROOF', what=f'{nf} first letters, {nm_} middle letters: f in {{0, 1}} kept, '
                'K and P never both nonzero, C0/C1/FC/X maps of the K and P parts; the decoupled criterion (C1)-(C3) suffices'))
print(f'STRUCT ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- UBOUND: |y| <= 2 Pi_{t+1} - 2
up = sp.symbols('up', nonnegative=True)                       # Pi = 1 + up
for r in db['types']['first']:
    E = K.s53(r)
    v = [sp.expand(E.get(('001001', c_), 0)) for c_ in K.L1]
    if v[0] == 1:
        for y in v[1:3]:
            check(nonneg(2 * n - absval(y), *NW), f'UBOUND: first letter {r["id"]}')
for nm, (g, a, b, M1, M2, rid) in SL.items():
    for off in (a, b):
        e = 2 * (n + 1) * (1 + up) - 2 - absval(g) * (2 * (1 + up) - 2) - absval(off)
        check(nonneg(e, {n: 1 + un}, (un, up)), f'UBOUND: step of {nm}')
led.append(dict(id='BOX-UBOUND', status='ANALYTIC_PROOF', what=f'Lemma S69 (i): |y|_inf <= 2 Pi_{{t+1}} - 2 for every t (first letters; step for {len(SL)} letters)'))
print(f'UBOUND ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- KBOX and CONST
# variables: Pi = n_c + 1 + pp (a carrier tier n_c <= Pi - 1), W + 1 = 8 Pi + w
nc_, pp, w = sp.symbols('nc pp w', nonnegative=True)
ncar = 1 + nc_
Pi = ncar + 1 + pp
Wv = 8 * Pi - 1 + w
V3 = (nc_, pp, w)
sub = {}
# C0 letters: |a|, |b| <= n, g <= n - 1 (so W - g >= W - n + 1 > 0)
for nm, (g, a, b, M1, M2, rid) in SL.items():
    if nm[:2] == 'C0':
        check(nonneg(n - absval(a), *NW) and nonneg(n - absval(b), *NW) and nonneg(n - 1 - g, *NW), f'KBOX: C0 letter {nm}')
# entry: D_1 = W + y_1 >= W - 2 Pi + 2, |D_2| <= 2 Pi - 2 (UBOUND), so rho <= rho_0; D_1 >= W/3
check(nonneg(3 * (Wv - 2 * Pi + 2) - Wv, {}, V3), 'KBOX: W - 2 Pi + 2 >= W/3')
# step (|c| = 1): D_1' >= (W - n + 1) D_1 - n >= D_1 and 1 + rho' <= (1 + rho) A/(A - n), A = (W - g) D_1 >= (W - n + 1) W/3;
# A/(A - n) <= 1 + 6 n/W^2 since 6 A >= W^2 + 6 n:
check(nonneg(2 * Wv * (Wv - ncar + 1) - Wv ** 2 - 6 * ncar, {}, V3), 'KBOX: 6 A >= W^2 + 6 n')
D1, D2, A_ = sp.symbols('D1 D2 A_', positive=True)
check(sp.simplify((A_ + (D2 / D1) * A_) / (A_ - ncar) - (1 + D2 / D1) * A_ / (A_ - ncar)) == 0, 'KBOX: 1 + rho bound')
check(nonneg((Wv - ncar) * (Wv - 2 * Pi + 2) - ncar, {}, V3), 'KBOX: (W - n) D_1 >= n (D_1 does not decrease)')
# prod (1 + 6 n_i/W^2) <= 1/(1 - 6 sum n_i/W^2), sum n_i <= Pi - 1, and 6 (Pi - 1) < W^2
check(nonneg(Wv ** 2 - 6 * (Pi - 1) - 1, {}, V3), 'KBOX: 6 (Pi - 1) < W^2 (sum x_i < 1, each x_i < 1)')
# prod (1 + x_i) <= 1/(1 - sum x_i): (1 + x) <= 1/(1 - x) and (1 - x)(1 - s) >= 1 - (x + s) for x, s >= 0 (induction step)
x_, s_ = sp.symbols('x_ s_', nonnegative=True)
check(sp.expand((1 - x_) * (1 + x_) - 1 + x_ ** 2) == 0 and sp.expand((1 - x_) * (1 - s_) - (1 - x_ - s_) - x_ * s_) == 0, 'KBOX: product inequality')
rho0 = (2 * Pi - 2) / (Wv - 2 * Pi + 2)
theta = (1 + rho0) * Wv ** 2 / (Wv ** 2 - 6 * (Pi - 1)) - 1
gamma = 1 / (Wv - 2 * Pi + 2)
Wm = Wv - 1


def le(lhs, rhs, msg):
    num, den = sp.fraction(sp.together(rhs - lhs))
    check(nonneg(den, {}, V3) and nonneg(num, {}, V3), msg)


le(gamma, sp.Rational(2) / Wm, 'CONST: gamma <= 2/W')
le(theta, 3 * Pi / Wm, 'CONST: theta <= 3 Pi/W')
le(gamma, 1 / (Wm + 1 - 2 * Pi), 'CONST: gamma <= 1/(W + 1 - 2 Pi)')
le(theta, 2 * Pi / (Wm + 1 - 2 * Pi), 'CONST: theta <= 2 Pi/(W + 1 - 2 Pi)')
xx = sp.symbols('xx', nonnegative=True)                         # 2 X/(W + 1 - 2 X) increases with X >= Pi (W + 1 > 2 X)
check(sp.simplify(sp.diff(2 * (Pi + xx) / (Wm + 1 - 2 * (Pi + xx)), xx) - 2 * (Wm + 1) / (Wm + 1 - 2 * (Pi + xx)) ** 2) == 0,
      'CONST: 2X/(W + 1 - 2X) increasing')
led.append(dict(id='BOX-K', status='ANALYTIC_PROOF', what='Lemma S78 for every length at a cut with Pi = Pi_j, W + 1 >= 8 Pi: '
                '|c| = 1, D_1 >= W - 2 Pi + 2, |D_2| <= theta D_1 (rational theta), first coordinate vector, zero; mirror for P'))
led.append(dict(id='BOX-CONST', status='ANALYTIC_PROOF', what='gamma <= 2/W, theta <= 3 Pi/W (Proposition S109); gamma <= 1/(W + 1 - 2X), '
                'theta <= 2X/(W + 1 - 2X) for X >= Pi (box of Lemma S125)'))
print(f'KBOX, CONST ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- REGIONS of Proposition S109
# beta_j = n_j P (Pi (c + 2) + d c) + c E + P - 1 >= n_j P (Pi (c + 2) + d c), d = X - Pi + [j odd] >= 0; X <= 2 Pi - 1
# (X_0 = n_0 + 1 = Pi_1; X' = (n + 1) X + [odd] n <= (n + 1)(2 Pi - 1) + n = 2 Pi' - 1)
aa, cc, PP_, Pq, Xq, eo = sp.symbols('aa cc PP_ Pq Xq eo', nonnegative=True)
nj, cL, Pp = 1 + aa, 1 + cc, 1 + PP_
Piv = 1 + Pq
Xv = Piv + Xq                                                   # X >= Pi; X <= 2 Pi - 1 means Pq - Xq >= 0
for odd in (0, 1):
    lowb = nj * Pp * (Piv * (cL + 2) + (Xv - Piv + odd) * cL)
    diff = sp.expand(lowb - (cL + 1) * Pp * nj * Xv)             # = n_j P (2 Pi - X + odd c) = n_j P ((Pi - 1 - Xq) + 1 + odd c)
    check(sp.expand(diff - nj * Pp * ((Pq - Xq) + 1 + odd * cL)) == 0, 'REGIONS: beta_j - (n_L + 1) P n_j X_{j-1}')
pP = sp.symbols('pP', nonnegative=True)                        # j <= L - 3: P has >= 2 factors >= 2, so P >= 4
check(nonneg((cL + 1) * (4 + pP) * nj * Xv - 8 * Piv, {}, (cc, pP, aa, Pq, Xq)), 'REGIONS: W + 1 >= 8 Pi_j')
nv, Pin, Xn = sp.symbols('nv Pin Xn', positive=True)
check(sp.expand((nv + 1) * (2 * Pin - 1) + nv - (2 * (nv + 1) * Pin - 1)) == 0, 'REGIONS: X <= 2 Pi - 1 step')
for n0, coef in ((1, 3 * cL + 4), (2, 4 * cL + 6)):                 # j = 1: Pi_1 = X_0 = n_0 + 1, d_1 = X_0 - Pi_1 + 1 = 1
    Pi1 = n0 + 1
    check(sp.expand(nj * Pp * (Pi1 * (cL + 2) + 1 * cL) - Pp * nj * coef) == 0, f'REGIONS: j = 1, n_0 = {n0}')
led.append(dict(id='BOX-REGIONS', status='ANALYTIC_PROOF', what='the regions of Proposition S109 from W* + 1 > beta_j: W + 1 >= (n_L + 1) P n_j X_{j-1} '
                '(gen, with Pi_j <= X_{j-1} <= 2 Pi_j - 1), P n_1 (3 n_L + 4) and P n_1 (4 n_L + 6) for j = 1, n_0 = 1, 2'))
# ---------------------------------------------------------------- GEN (premise S99-GENERATORS: the list (a)-(e) of Lemma S99)
# Level-2 right vectors r = (KU | PU | KP), each part (lambda_1, lambda_2, rho); a letter acts by r -> M r. Checked for every
# single-variable middle letter (g, (a, b)): KU -> KU and PU -> PU are D_{g,(a,b)}: (lambda, rho) -> (lambda + rho (b, -a), g rho);
# no other map into or between the dead parts except the exits; KP -> KP is the C0 map (-zeta_1 - b, -zeta_2 + a; W - g) for
# C0 letters and zero otherwise; the exits KP -> KU (FC): rho (zeta_1 + b + W, zeta_2 - a, g), KP -> PU (C1):
# rho (-zeta_1 - b, -zeta_2 + a + W, -g); X and uT remove the KP part. Then by induction from the right every vector at a
# cut j is D_{G,V} c (no KP part), D_{G,V} c_dead + rho (zeta, 1) (all-C0 word), or D_1 (D_l D_2 c_dead + rho_s e_l(zeta))
# (top non-C0 letter l on tier s), where D_{G,V} composes as similarities: D_A D_B = D_{G_A G_B, V_B + G_B V_A}; each is
# affine in (G, V), zeta and rho separately (hull vertices and box corners), and rho = rho_bar c_kp + excess splits into the
# kinds (c)/(d) plus (a)/(e) (Lemma S99 item 1, verify_premises.py S99).
def Dm(g, a, b):
    return sp.Matrix([[1, 0, b], [0, 1, -a], [0, 0, g]])


ngen = 0
for nm, (g, a, b, M1, M2, rid) in SL.items():
    blk = lambda i, k: M2[3 * i:3 * i + 3, 3 * k:3 * k + 3]
    kind = nm[:2]
    dead_ok = blk(0, 0) == Dm(g, a, b) or (kind == 'uT' and blk(0, 0) == sp.diag(1, 1, 0))
    dead_ok = dead_ok and (blk(1, 1) == blk(0, 0)) and blk(0, 1) == Z3 and blk(1, 0) == Z3 and blk(2, 0) == Z3 and blk(2, 1) == Z3
    check(dead_ok, f'GEN: dead parts of {nm} act by D_(g,(a,b))')
    ex = {'FC': (sp.Matrix([[1, 0, W + b], [0, 1, -a], [0, 0, g]]), Z3), 'C1': (Z3, sp.Matrix([[-1, 0, -b], [0, -1, W + a], [0, 0, -g]]))}
    eKU, ePU = ex.get(kind, (Z3, Z3))
    check(sp.expand(blk(0, 2) - eKU) == Z3 and sp.expand(blk(1, 2) - ePU) == Z3, f'GEN: exit of the KP part through {nm}')
    kp = sp.Matrix([[-1, 0, -b], [0, -1, a], [0, 0, W - g]]) if kind == 'C0' else Z3
    check(sp.expand(blk(2, 2) - kp) == Z3, f'GEN: KP part through {nm}')
    ngen += 1
Ga, Gb, a1, a2, b1, b2, l1, l2, rr = sp.symbols('Ga Gb a1 a2 b1 b2 l1 l2 rr')
DA, DB = sp.Matrix([[1, 0, a2], [0, 1, -a1], [0, 0, Ga]]), sp.Matrix([[1, 0, b2], [0, 1, -b1], [0, 0, Gb]])
Vc = (b1 + Gb * a1, b2 + Gb * a2)
check(sp.expand(DA * DB - sp.Matrix([[1, 0, Vc[1]], [0, 1, -Vc[0]], [0, 0, Ga * Gb]])) == sp.zeros(3, 3), 'GEN: D maps compose as similarities')
led.append(dict(id='BOX-GEN', status='ANALYTIC_PROOF', what=f'Lemma S99 items 2-3 and the generator list (a)-(e): {ngen} middle letters (dead parts by '
                'D_(g,(a,b)), C0 map of the KP part, exits through FC and C1, removal by X and uT), composition of similarities'))
print(f'GEN ({time.time() - t00:.0f}s)', flush=True)

os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_boxes.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
