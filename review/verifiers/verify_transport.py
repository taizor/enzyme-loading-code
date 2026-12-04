"""v2.14 Priority A: the unified transport lemma (notes/TRANSPORT.md), independently of code/.

    python3 review/verifiers/verify_transport.py

Reads research/TIER_LETTER_DATABASE.json, certificates/generator_cones.json, lib/transport.py, lib/core_d.py,
lib/letters.py, lib/exact.py; nothing under code/, no pickles, no floating point.

LETTERS   the 24 dead letters (single-variable middle generators) and the signs of g, v1, v2 for every n >= 1.
AFFINE    the affine rule: the image of an interval shrunk by (s_lo, s_hi) is the image of the full interval shrunk by
          |g| (s_lo, s_hi) (sides exchanged when g < 0), for every letter, block and parity (symbolic identities).
MARGINS   the table of the 192 margins mu (2 blocks x 24 letters x 2 parities x 2 sides), as exact polynomials.
S127      every margin >= 0                                             (row L149: 96 cases per block)
S128      non-carriers: mu >= D(X - 1) - 1; >= D(X - 1) except exactly one (letter, side) per block, short by
          1 - n(D - 1) - kappa - (n + 1) rho; C0 non-carriers with n >= 2: mu >= 2 D(X - 1)      (row L150)
S130      C0 non-carriers with n = 1: mu >= D(X - 1)                                             (row L152)
S133      carriers: g = -(n + 1), mu >= 0, and mu >= 2n on one side when the source tier is even
DXPLUS    the extra 1 on the side that carries D X: non-exit non-carriers mu >= D(X - 1) + 1; C0 non-carriers as well,
          except n = 1 with an even target tier (epsilon = 0), where the excess is exactly (D - 1) + kappa + rho  (row P156x)
BASE      the start at the rise tier j: j odd is the interval with kappa = 0; for j even the box [-D X_j, D X_j] is the
          interval with one side enlarged by D, and the S127, S128, S130 and DXPLUS statements hold from it with
          kappa_{j+1} = (n + 1) rho
KAPPA     kappa_t <= 2 rho (P_t - 1), so kappa_{L-1} < 2 P rho, for every length (induction step symbolic)
PROPAGATE every length: Corollary S129, the C0 shrink of Lemma S130, and the kind (d) shrink of Proposition S134
          S >= (D(X_{s-1} - 1) + [T odd] eps) Q_3 + [T even] 2 e_3 (the parities of the sides by enumeration, the steps
          symbolically, e_3 = X_{L-1} - Q_3 X_s by the recursion)
REGRESS   exact rational regression: random sizes, words, D, rho; the composed similarity of each word maps the corners
          of the start box into the predicted intervals at L - 1
Writes review/out/ledger_transport.json.
"""
import json, os, random, sys, time
from fractions import Fraction as Fr
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check, nonneg_coeffs as nonneg_c
import transport as T

t00 = time.time()
led = []
rnd = random.Random(2214)
n, X, D, kap, rho, s_lo, s_hi = T.n, T.X, T.D, T.kap, T.rho, T.s_lo, T.s_hi
sub2 = {**T.SUB, n: 2 + T.N}                       # n >= 2
DEF = D * (X - 1)

# ---------------------------------------------------------------- LETTERS
L = T.letters()
check(len(L) == 24, f'24 dead letters expected, found {len(L)}')
check(sorted({nm[:2] for nm in L}) == ['C0', 'C1', 'FC', 'X:'], 'letter families C0, C1, FC, X')
check(all(sum(1 for nm in L if nm.startswith(f)) == 6 for f in ('C0', 'C1', 'FC', 'X:')), 'six letters per family')
for nm in T.CARRIERS:
    g, v1, v2 = L[nm]
    check(sp.expand(g + n + 1) == 0 and {sp.expand(v1), sp.expand(v2)} == {0, -n}, f'{nm}: a carrier (g = -(n + 1), offsets (0, -n))')
for nm, (g, v1, v2) in L.items():
    for e in (g, v1, v2):
        check(T.coeffs_sign(e, (T.N,), {n: 1 + T.N}) is not None, f'{nm}: the sign of {e} is fixed for n >= 1')
    if nm not in T.CARRIERS:
        check(T.nonneg(n - g) and T.nonneg(n + g), f'{nm}: |g| <= n for a non-carrier')
print(f'LETTERS: 24 letters, signs fixed for n >= 1 ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- AFFINE
na = 0
for b in T.BLOCKS:
    for nm, let in L.items():
        c = T.affine(b, let)[0]
        sc = T.coeffs_sign(c, (T.N,), {n: 1 + T.N})
        ac = sc * c
        for par in (0, 1):
            A, B = T.interval(b, par)
            A0, B0 = T.image(b, let, A, B)
            A1, B1 = T.image(b, let, A, B, s_lo, s_hi)
            want = (A0 - ac * s_lo, B0 - ac * s_hi) if sc >= 0 else (A0 - ac * s_hi, B0 - ac * s_lo)
            check(sp.expand(A1 - want[0]) == 0 and sp.expand(B1 - want[1]) == 0, f'affine rule {b} {nm} parity {par}')
            na += 1
led.append(dict(id='TR-AFFINE', status='ANALYTIC_PROOF',
                what=f'the affine rule of the transport (shrinks multiplied by |g|, sides exchanged for g < 0): {na} symbolic identities'))

# ---------------------------------------------------------------- MARGINS and the lemmas
TAB, _ = T.table()
check(len(TAB) == 96, 'margin table: 2 blocks x 24 letters x 2 parities')
cnt = {}
def tick(k):
    cnt[k] = cnt.get(k, 0) + 1
short = {}
for (b, nm, par), (ml, mh) in TAB.items():
    for side, m in (('lo', ml), ('hi', mh)):
        check(T.nonneg(m), f'S127: margin {b} {nm} parity {par} {side} is >= 0'); tick('S127')
        if nm in T.CARRIERS:
            room_side = 'hi' if b == 'U' else 'lo'
            if par == 0 and side == room_side:
                check(T.nonneg(m - 2 * n), f'S133: carrier {b} {nm}: room 2n on the {side} side for an even source'); tick('S133')
            continue
        check(T.nonneg(m - (DEF - 1)), f'S128: {b} {nm} parity {par} {side}: shrink D(X - 1) - 1'); tick('S128')
        if not T.nonneg(m - DEF):
            short[(b, nm, par, side)] = sp.expand(DEF - m)
        if nm.startswith('C0'):
            check(T.nonneg(m - 2 * DEF, sub=sub2), f'S128: C0 non-carrier {b} {nm} {par} {side}: 2 D(X - 1) for n >= 2'); tick('S128-C0')
            check(T.nonneg(sp.expand(m - DEF).subs(n, 1), (T.Y, T.E, T.Kv, T.R)), f'S130: {b} {nm} {par} {side}: D(X - 1) at n = 1'); tick('S130')
want_short = {('U', 'FC:00/10', 0, 'hi'), ('K', 'C1:01/10', 0, 'lo')}
check(set(short) == want_short, f'S128: the exact shrink D(X - 1) fails exactly at {sorted(want_short)}, found {sorted(short)}')
for k, v in short.items():
    check(sp.expand(v - (1 - n * (D - 1) - kap - (n + 1) * rho)) == 0, f'S128: {k} is short by 1 - n(D - 1) - kappa - (n + 1) rho')
check(cnt == {'S127': 192, 'S133': 4, 'S128': 176, 'S128-C0': 32, 'S130': 32}, f'case counts {cnt}')
led.append(dict(id='TR-S127', status='ANALYTIC_PROOF', what='Lemma S127 (row L149): 192 margins >= 0 (96 per block), every n, X >= 2, D >= 1, kappa, rho >= 0'))
led.append(dict(id='TR-S128', status='ANALYTIC_PROOF',
                what='Lemma S128 (row L150): non-carriers shrink by D(X - 1) - 1 (176 cases), exactly D(X - 1) except FC:00/10 (U, hi) and C1:01/10 (K, lo) for an even source; C0 non-carriers 2D(X - 1) for n >= 2'))
led.append(dict(id='TR-S130', status='ANALYTIC_PROOF', what='Lemma S130 (row L152): C0 non-carriers with n = 1 shrink by D(X - 1) (32 cases)'))
led.append(dict(id='TR-S133', status='ANALYTIC_PROOF', what='Lemma S133: carriers g = -(n + 1), room >= 0, and >= 2n on the U upper (K lower) side for an even source'))

# ---------------------------------------------------------------- DXPLUS (row P156x)
nx = 0
eps0 = set()
for (b, nm, par), (ml, mh) in TAB.items():
    if nm in T.CARRIERS or nm[:2] == T.EXIT[b]:
        continue
    side = T.dx_side(b, 1 - par)
    m = ml if side == 'lo' else mh
    nx += 1
    if nm.startswith('C0'):
        check(T.nonneg(m - DEF - 1, sub=sub2), f'DXPLUS: {b} {nm} {par}: n >= 2')
        if T.nonneg(m - DEF - 1):
            continue
        ex = sp.expand((m - DEF).subs(n, 1))
        check(par == 1 and ex == sp.expand(D - 1 + kap + rho), f'DXPLUS: {b} {nm}: fails only for an even target tier, excess (D - 1) + kappa + rho')
        eps0.add((b, nm))
    else:
        check(T.nonneg(m - DEF - 1), f'DXPLUS: {b} {nm} parity {par}: extra 1 on the D X side')
check(eps0 == {('U', 'C0:00/01'), ('K', 'C0:01/00')}, f'epsilon = 0 exactly for one C0 letter per block, found {eps0}')
led.append(dict(id='TR-DXPLUS', status='ANALYTIC_PROOF',
                what=f'Proposition S134 extra 1 on the D X side (row P156x): {nx} (block, letter, parity) cases; epsilon = 0 only for C0:00/01 (U) and C0:01/00 (K) with n = 1 on an even tier, where the excess is (D - 1) + kappa + rho'))
print(f'MARGINS: {cnt}, D X side {nx} ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- BASE
# Lemma S125 boxes at the rise tier j (D = 1 + delta): U: l2/l0 in [-X_j D, s_j D], K: l5/l4 in [-s_j D, X_j D], s_j = X_j - [j odd]
for b in T.BLOCKS:
    for jpar in (0, 1):
        sj = X - (1 if jpar == 1 else 0)
        box = (X * D, sj * D) if b == 'U' else (sj * D, X * D)
        A, B = T.interval(b, jpar, X, 0)
        if jpar == 1:
            check(sp.expand(box[0] - A) == 0 and sp.expand(box[1] - B) == 0, f'BASE: {b}, j odd: the box is the interval with kappa = 0')
        else:
            enl = (sp.expand(A - box[0]), sp.expand(B - box[1]))
            check(enl == ((-D, 0) if b == 'U' else (0, -D)), f'BASE: {b}, j even: the box is the interval with one side enlarged by D')
nb = {}
for b in T.BLOCKS:
    sl_, sh_ = (-D, 0) if b == 'U' else (0, -D)
    for nm, let in L.items():
        ml, mh = (sp.expand(m.subs(kap, 0)) for m in T.margins(b, let, 0, sl_, sh_))
        for side, m in (('lo', ml), ('hi', mh)):
            check(T.nonneg(m), f'BASE: {b} {nm} {side} >= 0'); nb['S127'] = nb.get('S127', 0) + 1
            if nm in T.CARRIERS:
                continue
            check(T.nonneg(m - DEF + 1), f'BASE: {b} {nm} {side} shrink D(X - 1) - 1'); nb['S128'] = nb.get('S128', 0) + 1
            if not T.nonneg(m - DEF):
                check((b, nm, side) in (('U', 'FC:00/10', 'hi'), ('K', 'C1:01/10', 'lo')), f'BASE: {b} {nm} {side} exact shrink')
            if nm.startswith('C0'):
                check(T.nonneg(sp.expand(m - DEF).subs(n, 1), (T.Y, T.E, T.R)), f'BASE: {b} {nm} {side} C0 n = 1')
                check(T.nonneg(m - 2 * DEF, sub=sub2), f'BASE: {b} {nm} {side} C0 n >= 2')
                nb['C0'] = nb.get('C0', 0) + 1
            if nm[:2] != T.EXIT[b] and side == T.dx_side(b, 1):
                check(T.nonneg(m - DEF - 1), f'BASE: {b} {nm}: extra 1 on the D X side (odd target tier: epsilon = 1)'); nb['DX'] = nb.get('DX', 0) + 1
check(nb == {'S127': 96, 'S128': 88, 'C0': 16, 'DX': 32}, f'BASE counts {nb}')
led.append(dict(id='TR-BASE', status='ANALYTIC_PROOF',
                what=f'the start at the rise tier: j odd is the interval with kappa = 0; j even (box enlarged by D on one side) maps into the interval at j + 1 with kappa = (n + 1) rho, with the same shrinks ({nb})'))

# ---------------------------------------------------------------- KAPPA
P, P1 = sp.symbols('P P1', positive=True)
k_ind = sp.expand(rho * (2 * (n + 1) * P - 2) - (n + 1) * (rho * (2 * P - 2) + rho))
check(T.nonneg(k_ind) and T.nonneg(sp.expand(rho * (2 * (n + 1) - 2) - (n + 1) * rho)), 'KAPPA: kappa_t <= 2 rho (P_t - 1) is kept by one tier and holds at j + 1')
led.append(dict(id='TR-KAPPA', status='ANALYTIC_PROOF', what='kappa_{L-1} <= 2 rho (P - 1) < 2 P rho for both parities of j, every length'))

# ---------------------------------------------------------------- PROPAGATE (every length)
# (i) X_i - 1 >= (n_i + 1)(X_{i-1} - 1), any parity
for par in (0, 1):
    check(T.nonneg(sp.expand(T.next_X(par) - 1 - (n + 1) * (X - 1))), 'X_i - 1 >= (n_i + 1)(X_{i-1} - 1)')
# (ii) carriers: a shrink (sig_lo, sig_hi) >= 0 becomes ((n + 1) sig_hi + mu_lo, (n + 1) sig_lo + mu_hi) (AFFINE, g = -(n + 1)),
# so a two-sided shrink sigma >= 0 is multiplied by n + 1 (Corollary S129, Lemma S130's m_c), and the side that reaches the
# end side at L - 1 alternates. Kind (d): the end side is the lower U end and the upper K end.
def end_side(b, t, Lm1):
    e = 'lo' if b == 'U' else 'hi'
    return e if (Lm1 - t) % 2 == 0 else ('hi' if e == 'lo' else 'lo')
for b in T.BLOCKS:
    room = 'hi' if b == 'U' else 'lo'
    for Lm1 in (0, 1):
        for s in (0, 1):
            # the D X side of the target tier s reaches the end side iff T is odd (L - 1 odd)
            check((T.dx_side(b, s) == end_side(b, s, Lm1)) == (Lm1 == 1), f'PROPAGATE {b}: D X side at s reaches the end iff T odd')
        for u in (0, 1):
            # the room 2 n_u of a carrier on an odd tier u (even source) reaches the end side iff T even (L - 1 even)
            if u == 1:
                check((room == end_side(b, u, Lm1)) == (Lm1 == 0), f'PROPAGATE {b}: carrier room at odd u reaches the end iff T even')
# the induction step of F_t = (base) Q_t + 2 O_t: F' = (n + 1) F + 2 n [t + 1 odd][room on the end side], with O following the
# odd X offset recursion O' = (n + 1) O + [t + 1 odd] n, so that O_{L-1} = e_3 = X_{L-1} - Q_3 X_s when the room reaches the end
Fb, O, Q, Xs = sp.symbols('Fb O Q Xs')
for par1 in (0, 1):
    Xt = Q * Xs + O                                  # X_t = Q_t X_s + e_t
    check(sp.expand(T.next_X(par1).subs(X, Xt) - ((n + 1) * Q * Xs + ((n + 1) * O + (n if par1 == 1 else 0)))) == 0,
          'e_t: X_t = Q_t X_s + e_t with the odd offset recursion')
    F = Fb * Q + 2 * O
    Fn = (n + 1) * F + (2 * n if par1 == 1 else 0)
    check(sp.expand(Fn - (Fb * (n + 1) * Q + 2 * ((n + 1) * O + (n if par1 == 1 else 0)))) == 0, 'kind (d) shrink: induction step')
led.append(dict(id='TR-PROPAGATE', status='ANALYTIC_PROOF',
                what='every length: Corollary S129 and Lemma S130 (shrinks multiplied by n + 1 through carriers), kind (d) shrink S >= (D(X_{s-1} - 1) + [T odd] eps) Q_3 + [T even] 2 e_3 at the lower U (upper K) end'))
print(f'BASE, KAPPA, PROPAGATE ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- S125 (row L147): sided boxes after the rise letter
# Level-1 row at the cut j - 1 (t = j - 1): leads f = p0, d1 = p4, q2 = p8 > 0; U ratios p1/p0, p2/p0 in [-(X - 1), X]
# (t even) or [-X, X - 1] (t odd) (premise SIDED); |p3|/p4, |p6|/p8 <= GA, |p5|/p4, |p7|/p8 <= TH with
# 0 <= GA <= 1/(W + 1 - 2X), 0 <= TH <= 2X/(W + 1 - 2X) (Lemma S101: premise S78-S109); W + 1 >= 8 n X (proved below).
# For every two-variable middle letter M (level-1 -> level-2 block in the S53 convention), every level-2 row (lead 0, 4, 8),
# every other coordinate x of the row, both signs and every group g (U, K, P): x <= sum_g A_g lead_g and
# lead >= sum_g lam_g lead_g with lam_g >= 0 and T lam_g - A_g >= 0, T the box end of Lemma S125; every quantity is affine
# in GA and in TH, so the four corners suffice; coefficient tests in n - 1, X - 2, w = W + 1 - 8 n X.
import core_d as KD
Wn = KD.W
db = KD.load_db()
mats = []
for r in db['types']['mid']:
    if KD.ncols(r) != 2:
        continue
    M = KD.block(KD.s53(r), KD.L1, KD.L2)
    if any(e != 0 for e in M):
        mats.append((r['id'], M.applyfunc(sp.expand)))
check(len(mats) == 219, f'S125: 219 two-variable middle letters, found {len(mats)}')
Nw, Yw, ww = sp.symbols('Nw Yw ww', nonnegative=True)
SUBW = {n: 1 + Nw, X: 2 + Yw, Wn: 8 * (1 + Nw) * (2 + Yw) - 1 + ww}
def sgnW(e):
    e = sp.expand(sp.sympify(e))
    if e == 0:
        return 0
    cs = sp.Poly(sp.expand(e.subs(SUBW)), Nw, Yw, ww).coeffs()
    return 1 if all(c >= 0 for c in cs) else (-1 if all(c <= 0 for c in cs) else None)
def absb(e):
    s = sgnW(e)
    if s is not None:
        return s * e
    return sum(abs(c) * sp.prod([v ** k for v, k in zip((n, Wn), m)]) for m, c in sp.Poly(sp.expand(e), n, Wn).terms())
GRP = {0: 'U', 1: 'U', 2: 'U', 3: 'K', 4: 'K', 5: 'K', 6: 'P', 7: 'P', 8: 'P'}
GA, TH = sp.symbols('GA TH')
DENW = Wn + 1 - 2 * X
c125 = {'lam': 0, 'box': 0, 'indefinite': 0, 'rows': 0}
def corners_ok(ex, strict=False):
    for gv in (0, 1):
        for tv in (0, 1):
            nu, de = sp.fraction(sp.together(sp.sympify(ex).subs({GA: gv / DENW, TH: tv * 2 * X / DENW})))
            sd = sgnW(de)
            if sd is None or sd == 0 or sgnW(nu * sd) not in (0, 1):
                return False
            if strict and sp.expand((nu * sd).subs(SUBW)).subs({Nw: 0, Yw: 0, ww: 0}) <= 0:
                return False
    return True
for todd in (False, True):
    YLO, YHI = (-X, X - 1) if todd else (-(X - 1), X)
    IV = {0: (1, 1), 1: (YLO, YHI), 2: (YLO, YHI), 3: (-GA, GA), 4: (1, 1), 5: (-TH, TH), 6: (-GA, GA), 7: (-TH, TH), 8: (1, 1)}
    MAG = {1: X, 2: X, 3: GA, 5: TH, 6: GA, 7: TH}
    Xj = (n + 1) * X + (0 if todd else n); sj = Xj - (0 if todd else 1)
    Dd = 1 + 2 * (n + 1) * X / (Wn + 1); dP = 4 * (n + 1) * X / (Wn + 1)
    TG = {2: (Xj * Dd, sj * Dd), 5: (sj * Dd, Xj * Dd), 1: (sj * Dd / (Wn + 1), Xj * Dd / (Wn + 1)), 3: (sj * Dd / (Wn + 1), Xj * Dd / (Wn + 1)),
          6: (dP / (Wn + 1), (1 + dP) / (Wn + 1)), 7: ((1 + dP) / (Wn + 1), dP / (Wn + 1))}
    def bnd(e, si, upper):
        lo, hi = IV[si]
        if lo == hi:
            return e * lo
        s = sgnW(e)
        if s is None:
            c125['indefinite'] += 1
            return absb(e) * MAG[si] * (1 if upper else -1)
        if upper:
            return e * hi if s >= 0 else e * lo
        return e * lo if s >= 0 else e * hi
    for rid, M in mats:
        for off, lead in ((0, 0), (3, 4), (6, 8)):
            if all(M[si, x] == 0 for si in range(9) for x in range(off, off + 3)):
                continue
            c125['rows'] += 1
            lam = {'U': 0, 'K': 0, 'P': 0}
            for si in range(9):
                if M[si, lead] != 0:
                    lam[GRP[si]] += bnd(M[si, lead], si, False)
            for g in lam:
                if lam[g] != 0:
                    check(corners_ok(lam[g]), f'S125: lam_{g} >= 0, letter {rid}, lead {lead}, t odd {todd}'); c125['lam'] += 1
            check(any(lam[g] != 0 and corners_ok(lam[g], strict=True) for g in lam), f'S125: the lead l_{lead} > 0, letter {rid}')
            for x in range(off, off + 3):
                if x == lead:
                    continue
                for side in (1, -1):
                    al = {'U': 0, 'K': 0, 'P': 0}
                    for si in range(9):
                        if M[si, x] != 0:
                            al[GRP[si]] += bnd(side * M[si, x], si, True)
                    Tt = TG[x][1] if side == 1 else TG[x][0]
                    for g in al:
                        if al[g] != 0:
                            check(corners_ok(Tt * lam[g] - al[g]), f'S125: letter {rid} coord {x} side {side} group {g} t odd {todd}')
                            c125['box'] += 1
check(c125['lam'] + c125['box'] == 4286, f'S125: 4,286 cases expected, {c125}')
# W + 1 >= 8 n_j X_{j-1} for j <= L - 3 and W >= W*: X_{j-1} = Pi_j + d_j - [j odd] (X^ = Pi + E_1, d = E_1 + [j odd]),
# Pi_j = c_j + d_j, M_j = pr(j+1, L-1) >= 4, P_{j+1} = M_j (n_L + 1), S >= 0; and beta_j >= delta_j + 1, so W* + 1 > beta_j.
cc, dd, mm, ll, aa, SS = sp.symbols('cc dd mm ll aa SS', nonnegative=True)
nj, nL, Mj = 1 + aa, 1 + ll, 4 + mm
beta = nj * ((cc) * Mj * (nL + 2) + 2 * dd * Mj * (nL + 1)) + SS
delta = (2 * nj * (cc + dd) + 1) * Mj - 1
for iota in (0, 1):
    Xm = cc + dd + dd - iota
    check(nonneg_c(beta - 8 * nj * Xm, (cc, dd, mm, ll, aa, SS)), 'S125 domain: beta_j >= 8 n_j X_{j-1}')
for sub in ({dd: 1 + dd}, {dd: 0, cc: 1 + cc}):           # Pi_j = c + d >= 1 with c, d >= 0 (c + 2d >= 1)
    check(nonneg_c(sp.expand((beta - delta - 1).subs(sub, simultaneous=True)), (cc, dd, mm, ll, aa, SS)), 'S125 domain: beta_j >= delta_j + 1')
import domains
for _ in range(300):
    T_ = rnd.randint(4, 9); ns = [rnd.choice([1, 1, 2, 3, 4, 7]) for _ in range(T_)]; Lr = T_ - 1
    rl = domains.rule(ns)
    for j in range(0, Lr - 2):
        b_, d_ = rl[j]
        dj = domains.d_seq(ns, j); Pi = domains.pr(ns, 0, j - 1)
        check(domains.Xhat(ns, j) == Pi + dj - (j % 2), 'S125 domain: X_{j-1} = Pi_j + d_j - [j odd]')
        check(Pi - dj >= 0 and b_ >= 8 * ns[j] * domains.Xhat(ns, j) and b_ >= d_ + 1, 'S125 domain regression')
led.append(dict(id='TR-S125', status='ANALYTIC_PROOF',
                what=f"Lemma S125 (row L147): {c125['lam'] + c125['box']} cases ({c125}) for every n >= 1, X >= 2, W + 1 >= 8 n X; W* + 1 > beta_j >= 8 n_j X_{{j-1}} for j <= L - 3 proved; premises SIDED (level-1 U ratios) and S78-S109 (Lemma S101: gamma, theta)"))
print(f'S125: {c125} ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- REGRESS (exact rationals, actual composed similarities)
Lnum = {nm: tuple(sp.lambdify(n, e) for e in v) for nm, v in L.items()}
names = sorted(L)
nwords = nfail = 0
for trial in range(600):
    j = rnd.randint(1, 5)
    Lm1 = j + rnd.randint(1, 5)                     # tiers j + 1 .. L - 1
    ns = {t: rnd.choice([1, 1, 2, 3, 5]) for t in range(j + 1, Lm1 + 1)}
    Xj = rnd.randint(2, 30) if j % 2 else 2 * rnd.randint(1, 15)
    Dv = 1 + Fr(rnd.randint(0, 6), rnd.randint(1, 6)); rv = Fr(rnd.randint(0, 5), rnd.randint(1, 9))
    Xc, kc = {j: Xj}, {j: 0}
    for t in range(j + 1, Lm1 + 1):
        Xc[t] = (ns[t] + 1) * Xc[t - 1] + (ns[t] if t % 2 else 0); kc[t] = (ns[t] + 1) * (kc[t - 1] + rv)
    for b in T.BLOCKS:
        # start box at j (Lemma S125 with D)
        sj = Xj - (1 if j % 2 else 0)
        lo0, hi0 = (-Xj * Dv, sj * Dv) if b == 'U' else (-sj * Dv, Xj * Dv)
        if j % 2 == 0:
            lo0, hi0 = -Xj * Dv, Xj * Dv
        for _ in range(4):
            word = [rnd.choice(names) for _ in range(j + 1, Lm1 + 1)]
            G, V1, V2 = Fr(1), Fr(0), Fr(0)
            for t, nm in zip(range(j + 1, Lm1 + 1), word):
                g, v1, v2 = (Fr(int(f(ns[t]))) for f in Lnum[nm])
                G, V1, V2 = g * G, g * V1 + v1, g * V2 + v2
            imgs = []
            for r in (lo0, hi0):
                for r1 in (-rv, rv):
                    imgs.append(G * r + V2 - V1 * r1 if b == 'U' else G * r - V1 + V2 * r1)
            par = Lm1 % 2
            A = T.interval(b, par, Xc[Lm1], kc[Lm1])
            Av, Bv = (sp.Rational(e.subs(D, sp.Rational(Dv.numerator, Dv.denominator))) for e in A)
            check(all(-Av <= v <= Bv for v in imgs), f'REGRESS S127 {b} {word}')
            # kind (d) shrink at the end side when the last non-carrier is not an exit letter
            nc = [i for i, nm in enumerate(word) if nm not in T.CARRIERS]
            if nc:
                s = j + 1 + nc[-1]; nm = word[nc[-1]]
                if nm[:2] != T.EXIT[b]:
                    Q3 = 1
                    for t in range(s + 1, Lm1 + 1):
                        Q3 *= ns[t] + 1
                    e3 = Xc[Lm1] - Q3 * Xc[s]
                    eps = 0 if (nm.startswith('C0') and ns[s] == 1 and s % 2 == 0) else 1
                    Todd = (Lm1 % 2 == 1)
                    Sh = (Dv * (Xc[s - 1] - 1) + (eps if Todd else 0)) * Q3 + (0 if Todd else 2 * e3)
                    if b == 'U':
                        check(all(v >= -Av + Sh for v in imgs), f'REGRESS kind (d) shrink U {word} s = {s}')
                    else:
                        check(all(v <= Bv - Sh for v in imgs), f'REGRESS kind (d) shrink K {word} s = {s}')
                    nfail += 0
            nwords += 1
led.append(dict(id='TR-REGRESS', status='REGRESSION', what=f'{nwords} (word, block) cases with exact composed similarities: S127 and the kind (d) shrink'))
print(f'REGRESS: {nwords} words ({time.time() - t00:.0f}s)', flush=True)

os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_transport.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
