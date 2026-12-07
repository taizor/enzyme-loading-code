"""v2.26: the open start with a two-variable first letter, part 1: Lemmas S141, S143, S146 and the reduction of Proposition S142
to Proposition S137 (rows L163a, L163b, L165, L168_0, L168_a; notes/S141_S148.md), independently of code/.

    python3 review/verifiers/verify_s141.py

S141A   Lemma S141 (a): for each of the 72 open two-variable generators into level 1, the U ratio y_0 = (e_1, e_2)/f is an exact
        convex combination of three points of H'_1 (all closed words up to tier 1 of the extended path (n', n_0, ...)), or of
        D'_1 (dead words) for the 24 generators without a K or P row; weights rational, nonnegative for n', n_0 >= 1,
        W >= 3 n_0 - 1. The points are images of the closed first generators (n') under the 28 letters (n_0), recomputed here.
S141B   Lemma S141 (b): the 48 K or P rows have c = f > 0 and D_1 - |D_2| >= c (P: the mirror), for W >= 3 n_0 - 1.
WBOUND  W >= 3 n_0 - 1 and W >= 6 n_0 + 5: W* > beta'_1 - 1 >= n_0 (3 n' + 4) - 1 (rule form of tier 1 of the extended path:
        c = n', d = 1; S113-WSTAR) and W >= X_t + 2 Z_t + 2 for t <= L - 2 from W* + 1 >= n_L X'_{L'-1} (S112-S113-LAST) with
        X'_{t+1} = X_t + 2 Z_t + 1 (checked, both parities) and the growth of X + 2Z.
S143    Lemma S143 (a)-(c): the induction steps of Z + 1 <= X <= 3Z - 1 (and X <= 3Z - 4n - 1 for even t >= 2), of
        X_{L-1} = X_j M + S, Z_{L-1} = Z_j M + (M - 1 - S), 0 <= S <= M - 1, and of g_t = 3 Z_t - X_t - 1 >= 2 (n_0 - 1) pr(1, t)
        (+ 4 for even t >= 2), n_0 pr(1, t) <= Z_t.
S146C   Lemma S146 (c): e_t <= (n_t + 1) e_{t-1} and n_t e_{t-1} <= Z_{t-1}/2 (from e_0 = n_0^2 / (W - n_0 + 1), S143 (c) and
        W - n_0 + 1 > (n_t + 1)(X_{t-1} + Z_{t-1})).
S146A   Lemma S146 (a): base (the 72 starts lie in O_0 for W >= 6 n_0 + 5) and step: for every letter and every normal u of the
        octagon, (a, b).u + |g| O_{t-1}(sgn(g) u) <= O_t(u), checked as an affine function of (X, Z, e) on the polyhedra of the three
        cases (even target; odd target with e >= 2n/(n + 1); odd target with e <= 2n/(n + 1)), at every vertex and along every ray,
        exactly in n = 1 + p.
S146B   Lemma S146 (b): base (the 48 live rows: D_1 >= A_0 f, |D_2| <= (X_0 + e_0) D_1 / A_0) and step: C1/FC entries
        (D_1 >= W - O_t(-e_1) >= A_t, |D_2| <= X_t + e_t), carriers (W - g >= 1, X_t + e_t - X_{t-1} - e_{t-1} >= n in the three
        cases, so A_{t-1} - A_t >= n and the cone D_1 >= A, |D_2| <= rho D_1 is kept).
Writes review/out/ledger_s141.json.
"""
import itertools, json, os, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import core_d as K

t00 = time.time()
led = []
n, W = K.n, K.W
db = K.load_db()
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
SL = K.singles(db)
TRI = json.load(open(os.path.join(R_, 'certificates', 's141_triangles.json')))
npr, n0 = sp.symbols('np n0', positive=True)
ap, a0, v = sp.symbols('ap a0 v', nonnegative=True)


def sgnok(e, sub, vs):
    nu, de = sp.fraction(sp.together(sp.sympify(e).subs(sub)))
    nu, de = sp.expand(nu), sp.expand(de)
    if nu == 0:
        return True
    pn, pd = sp.Poly(nu, *vs).coeffs(), sp.Poly(de, *vs).coeffs()
    return (all(c >= 0 for c in pn) and all(c >= 0 for c in pd)) or (all(c <= 0 for c in pn) and all(c <= 0 for c in pd))


# ---------------------------------------------------------------- WBOUND
c_, M_, nL_, S_, d_ = sp.symbols('c_ M_ nL_ S_ d_', nonnegative=True)
beta1 = n0 * ((1 + c_) * M_ * (nL_ + 2) + 2 * M_ * (nL_ + 1)) + S_         # tier 1 of (n', n_0, ...): c = n' = 1 + c_, d = 1
e_ = sp.expand((beta1 - n0 * M_ * (3 * (1 + c_) + 4)).subs({nL_: 1 + d_}))
check(all(x >= 0 for x in sp.Poly(e_, n0, c_, M_, d_, S_).coeffs()), "WBOUND: beta'_1 >= n_0 M (3 n' + 4) >= 3 n_0 + 4 n_0")
Xs_, Zs_, ns_ = sp.symbols('Xs_ Zs_ ns_')
for tod in (0, 1):     # open tier t (parity tod) -> t + 1; extended tier t + 1 (parity 1 - tod) -> t + 2: X'_{t+1} = X_t + 2 Z_t + 1
    Xo = (ns_ + 1) * Xs_ + (ns_ if tod == 0 else 0); Zo = (ns_ + 1) * Zs_ + (0 if tod == 0 else ns_)
    Xe = (ns_ + 1) * (Xs_ + 2 * Zs_ + 1) + (ns_ if tod == 1 else 0)
    check(sp.expand(Xe - (Xo + 2 * Zo + 1)) == 0, "WBOUND: X'_{t+1} = X_t + 2 Z_t + 1 (step)")
check(sp.expand((n0 + 1) * 2 + n0 - (n0 + 1 + 2 * n0 + 1)) == 0, "WBOUND: X'_1 = X_0 + 2 Z_0 + 1 at n' = 1 (X' grows with n')")
# growth: X_{t+1} + 2 Z_{t+1} >= 2 (X_t + 2 Z_t) + 1 >= X_t + 2 Z_t + 2 (X + 2Z >= 3); so with W* + 1 >= n_L X'_{L'-1}
# (S112-S113-LAST for the extended path): W >= X_{L-1} + 2 Z_{L-1} >= X_t + 2 Z_t + 2 for t <= L - 2
pg, xg, zg = sp.symbols('pg xg zg', nonnegative=True)
for tod in (0, 1):
    Xv_, Zv_ = 2 + zg + xg, 1 + zg
    X1 = (2 + pg) * Xv_ + ((1 + pg) if tod == 0 else 0); Z1 = (2 + pg) * Zv_ + (0 if tod == 0 else (1 + pg))
    check(all(x >= 0 for x in sp.Poly(sp.expand(X1 + 2 * Z1 - (Xv_ + 2 * Zv_ + 2)), pg, xg, zg).coeffs()), 'WBOUND: X + 2Z grows by >= 2 per tier')
n1_ = sp.Symbol('n1_', nonnegative=True)               # X_1 + 2 Z_1 + 2 >= 6 n_0 + 5 (tier 1 <= L - 2 for L >= 3)
X1_ = (2 + n1_) * (n0 + 1) + (1 + n1_); Z1_ = (2 + n1_) * n0
check(all(x >= 0 for x in sp.Poly(sp.expand(X1_ + 2 * Z1_ + 2 - (6 * n0 + 5)), n0, n1_).coeffs()), 'WBOUND: W >= X_1 + 2 Z_1 + 2 >= 6 n_0 + 5')
led.append(dict(id='S141-WBOUND', status='ANALYTIC_PROOF', what="W* > n_0 (3 n' + 4) - 1 >= 3 n_0 - 1 (rule form, S113-WSTAR); W >= X_t + 2 Z_t + 2 for t <= L - 2 (X'_{t+1} = X_t + 2 Z_t + 1, S112-S113-LAST)"))

# ---------------------------------------------------------------- S141A, S141B
GF = set(gc['types']['first']['generators'])
GM = set(gc['types']['mid']['generators'])
H0, D0 = [], []
for r in db['types']['first']:
    if r['id'] in GF and K.ncols(r) == 1:
        E = K.s53(r)
        x = [sp.expand(sp.sympify(E.get(('001001', s), 0)).subs(n, npr)) for s in K.L1]
        if x[0] != 0:
            y = (sp.cancel(x[1] / x[0]), sp.cancel(x[2] / x[0]))
            H0.append(y)
            if all(e == 0 for e in x[3:]):
                D0.append(y)
lets = {nm: (sp.expand(g.subs(n, n0)), sp.expand(a.subs(n, n0)), sp.expand(b.subs(n, n0))) for nm, (g, a, b, *_r) in SL.items()}
img = lambda nm, p: (sp.expand(lets[nm][0] * p[0] + lets[nm][1]), sp.expand(lets[nm][0] * p[1] + lets[nm][2]))
H1 = {img(nm, p) for nm in lets for p in H0}
D1 = {img(nm, p) for nm in lets if nm.startswith(('X', 'uT')) for p in H0} | {img(nm, p) for nm in lets if nm.startswith('C0') for p in D0}
SUB3 = {npr: 1 + ap, n0: 1 + a0, W: 3 * (1 + a0) - 1 + v}
nA = nB = 0
starts = {}
for r in db['types']['mid']:
    if r['id'] in GM and K.ncols(r) == 2:
        E = K.s53(r)
        x = [sp.expand(sp.sympify(E.get(('000000', s), 0)).subs(n, n0)) for s in K.L1]
        if any(e != 0 for e in x[:3]) or any(e != 0 for e in x[3:]):
            starts[r['id']] = x
check(len(starts) == 72, f'S141A: 72 open two-variable generators into level 1 ({len(starts)})')
for sid, x in sorted(starts.items()):
    f = x[0]
    check(sgnok(f - 1, SUB3, (ap, a0, v)), f'S141A: f >= 1 for {sid}')
    y = (x[1] / f, x[2] / f)
    dead = all(e == 0 for e in x[3:])
    tri = [tuple(sp.sympify(c, locals={'np': npr, 'n0': n0}) for c in p) for p in TRI[sid]]
    check(all(p in (D1 if dead else H1) for p in tri), f'S141A: the points of {sid} are in {"D" if dead else "H"}\'_1')
    l = sp.symbols('l0:3')
    sol = sp.solve([sum(l[i] * tri[i][0] for i in range(3)) - y[0], sum(l[i] * tri[i][1] for i in range(3)) - y[1], sum(l) - 1], l, dict=True)
    check(len(sol) == 1 and all(sgnok(sol[0][li], SUB3, (ap, a0, v)) for li in l), f'S141A: convex weights of {sid}')
    nA += 1
    for (c, d1, d2), mir in ((x[3:6], False), (x[6:9], True)):
        if c == 0 and d1 == 0 and d2 == 0:
            continue
        D1_, D2_ = (d2, d1) if mir else (d1, d2)
        check(sp.expand(c - f) == 0 and sgnok(D1_ - D2_ - c, SUB3, (ap, a0, v)) and sgnok(D1_ + D2_ - c, SUB3, (ap, a0, v)), f'S141B: row of {sid}')
        nB += 1
check(nB == 48, 'S141B: 48 rows')
led.append(dict(id='S141-HULL', status='ANALYTIC_PROOF', what=f'Lemma S141 (a): {nA} open starts are exact convex combinations of points of H\'_1 (D\'_1 when dead) for W >= 3 n_0 - 1'))
led.append(dict(id='S141-ROWS', status='ANALYTIC_PROOF', what='Lemma S141 (b): 48 K/P rows with c = f > 0 and D_1 - |D_2| >= c (mirror for P)'))
print(f'S141 ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- S143
X, Z, p_, S, M = sp.symbols('X Z p_ S M')
nn_ = 1 + p_
dX, zz, ss, mm = sp.symbols('dX zz ss mm', nonnegative=True)
def nnpoly(e, vs):
    e = sp.expand(e)
    return e == 0 or all(c >= 0 for c in sp.Poly(e, *vs).coeffs())
# (a): Z + 1 <= X <= 3Z - 1; parametrize X = Z + 1 + dX, 3Z - 1 - X = zz >= 0 (so Z = (X + 1 + zz)/3)
Zv = (2 + dX + zz) / sp.Integer(2); Xv = Zv + 1 + dX
for odd in (True, False):
    Xn = (nn_ + 1) * Xv + (nn_ if odd else 0); Zn = (nn_ + 1) * Zv + (0 if odd else nn_)
    check(nnpoly(Xn - Zn - 1, (p_, dX, zz)) and nnpoly(3 * Zn - 1 - Xn, (p_, dX, zz)), 'S143: (a) step')
    if not odd:
        check(nnpoly(3 * Zn - 4 * nn_ - 1 - Xn, (p_, dX, zz)), 'S143: (a) even step X <= 3Z - 4n - 1')
# (b): S -> (n + 1) S + n (odd) or (n + 1) S (even), M -> (n + 1) M, 0 <= S <= M - 1 kept
for odd in (True, False):
    Sn = (nn_ + 1) * ss + (nn_ if odd else 0)            # ss = S >= 0
    Mv = 1 + ss + mm                                      # M - 1 - S = mm >= 0
    check(nnpoly(Sn, (p_, ss, mm)) and nnpoly((nn_ + 1) * Mv - 1 - Sn, (p_, ss, mm)), 'S143: (b) step')
# (c): g = 3Z - X - 1: g' = (n + 1) g (odd) and (n + 1) g + 4n (even); Z' >= (n + 1) Z
for odd in (True, False):
    Xn = (nn_ + 1) * X + (nn_ if odd else 0); Zn = (nn_ + 1) * Z + (0 if odd else nn_)
    g, gn = 3 * Z - X - 1, 3 * Zn - Xn - 1
    check(sp.expand(gn - ((nn_ + 1) * g + (0 if odd else 4 * nn_))) == 0, 'S143: (c) recursion of g')
check(sp.expand(3 * n0 - (n0 + 1) - 1 - 2 * (n0 - 1)) == 0, 'S143: (c) g_0 = 2 (n_0 - 1)')
led.append(dict(id='S143-CHAIN', status='ANALYTIC_PROOF', what='Lemma S143 (a)-(c): induction steps (both parities) and bases'))

# ---------------------------------------------------------------- S146
# (c): n_t e_{t-1} <= Z_{t-1}/2: e_{t-1} <= Pr e_0, e_0 = n_0^2/(W - n_0 + 1), W - n_0 + 1 >= (n + 1)(X + Z) + 1, X + Z >= 2Z >= 2 n_0 Pr
Pr, Wx = sp.symbols('Pr Wx', nonnegative=True)
# worst case: e = Pr n_0^2 / ((n + 1)(X + Z)), X + Z >= 2 n_0 Pr, Z >= n_0 Pr: n e <= n Pr n_0^2 / ((n + 1) 2 n_0 Pr) = n n_0 / (2 (n + 1)) <= n_0 / 2 <= Z / 2
check(nnpoly((sp.Rational(1, 2) * n0) * 2 * (nn_ + 1) - nn_ * n0, (p_, n0)), 'S146C: n e_{t-1} <= Z_{t-1}/2')
led.append(dict(id='S146-E', status='ANALYTIC_PROOF', what='Lemma S146 (c): e_t <= (n_t + 1) e_{t-1} <= pr(1, t) e_0 and n_t e_{t-1} <= Z_{t-1}/2 for W >= X_t + 2 Z_t + 2'))


def Oct(u, Xv, Zv, ev, odd):
    """the octagon O_t: large sides X in +e_1, +e_2 (t even) or -e_1, -e_2 (t odd), small sides X - 1 + e, diagonals X + Z"""
    if u[0] != 0 and u[1] != 0:
        return Xv + Zv
    pos = (u[0] > 0) or (u[1] > 0)
    return Xv if pos != odd else Xv - 1 + ev


NORM = [(1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]
pS = sp.Symbol('pS', nonnegative=True)
nS = 1 + pS


def ratnn(e):
    nu, de = sp.fraction(sp.together(sp.expand(e)))
    nu, de = sp.expand(nu), sp.expand(de)
    if nu == 0:
        return True
    pn, pd = sp.Poly(nu, pS).coeffs(), sp.Poly(de, pS).coeffs()
    return (all(c >= 0 for c in pn) and all(c >= 0 for c in pd)) or (all(c <= 0 for c in pn) and all(c <= 0 for c in pd))


Xs, Zs, Es = sp.symbols('Xs Zs Es')
CASES = {   # target parity, e' as a function of e, vertices (X, Z, e), rays
    'even': (False, lambda e: (nS + 1) * e, [(2, 1, 0), (2, 1, 1 / (2 * nS))], [(1, 0, 0), (1, 1, 0), (1, 1, 1 / (2 * nS))]),
    'odd, e >= 2n/(n+1)': (True, lambda e: (nS + 1) * e - 2 * nS,
                           [(4 * nS ** 2 / (nS + 1) + 1, 4 * nS ** 2 / (nS + 1), 2 * nS / (nS + 1))], [(1, 0, 0), (1, 1, 0), (1, 1, 1 / (2 * nS))]),
    'odd, e <= 2n/(n+1)': (True, lambda e: 0 * e,
                           [(2, 1, 0), (2, 1, 1 / (2 * nS)), (4 * nS ** 2 / (nS + 1) + 1, 4 * nS ** 2 / (nS + 1), 2 * nS / (nS + 1))], [(1, 0, 0), (1, 1, 0)]),
}
nst = 0
for cname, (todd, enew, verts, rays) in CASES.items():
    for nm, (g, a, b, *_r) in SL.items():
        gg, aa, bb = (sp.expand(x_.subs(n, nS)) for x_ in (g, a, b))
        co = sp.Poly(gg + 0 * pS, pS).coeffs()
        sg = 0 if gg == 0 else (1 if all(c >= 0 for c in co) else -1)
        for u in NORM:
            Xn = (nS + 1) * Xs + (nS if todd else 0); Zn = (nS + 1) * Zs + (0 if todd else nS)
            term = u[0] * aa + u[1] * bb + (0 if sg == 0 else sg * gg * Oct((sg * u[0], sg * u[1]), Xs, Zs, Es, not todd))
            L_ = sp.expand(Oct(u, Xn, Zn, enew(Es), todd) - term)
            for vx in verts:
                check(ratnn(L_.subs({Xs: vx[0], Zs: vx[1], Es: vx[2]})), f'S146A: {nm} on {u}, {cname}, vertex')
            lin = [sp.diff(L_, s_) for s_ in (Xs, Zs, Es)]
            for ry in rays:
                check(ratnn(sum(c_ * r_ for c_, r_ in zip(lin, ry))), f'S146A: {nm} on {u}, {cname}, ray')
            nst += 1
# the polyhedra: Z >= 1, X >= Z + 1, 0 <= e <= Z/(2n) (and the case bound); the vertex of the odd cases needs Z >= 4n^2/(n+1) >= 1
check(ratnn(4 * nS ** 2 / (nS + 1) - 1) and ratnn(1 / (2 * nS) - 0) and ratnn(2 * nS / (nS + 1) - 1 / (2 * nS)), 'S146A: the polyhedra')
# base: the 72 starts in O_0 (W >= 6 n_0 + 5)
SUB6 = {n0: 1 + a0, W: 6 * (1 + a0) + 5 + v}
e0 = n0 ** 2 / (W - n0 + 1)
for sid, x in sorted(starts.items()):
    y = (x[1] / x[0], x[2] / x[0])
    for u in NORM:
        check(sgnok(Oct(u, n0 + 1, n0, e0, False) - u[0] * y[0] - u[1] * y[1], SUB6, (a0, v)), f'S146A: base, {sid} on {u}')
led.append(dict(id='S146-OCT', status='ANALYTIC_PROOF', what=f'Lemma S146 (a): base (72 starts in O_0) and step ({nst} letter-normal-case inequalities, vertices and rays of the three polyhedra)'))
print(f'S146A ({time.time() - t00:.0f}s)', flush=True)
# (b) base
A0 = W - (n0 + 1) - e0
nb = 0
for sid, x in sorted(starts.items()):
    f = x[0]
    for (c, d1, d2), mir in ((x[3:6], False), (x[6:9], True)):
        if c == 0 and d1 == 0 and d2 == 0:
            continue
        D1_, D2_ = (d2, d1) if mir else (d1, d2)
        check(sgnok(D1_ / f - A0, SUB6, (a0, v)) and sgnok((n0 + 1 + e0) * D1_ / A0 - D2_, SUB6, (a0, v)) and sgnok((n0 + 1 + e0) * D1_ / A0 + D2_, SUB6, (a0, v)), f'S146B: base row of {sid}')
        nb += 1
# (b) step: entries: D_1 >= W - O_t(-e_1) >= W - X_t - e_t = A_t, |D_2| <= max O_t(+-e_2) <= X_t + e_t
for todd in (False, True):
    for u in ((-1, 0), (0, 1), (0, -1), (1, 0)):
        d = sp.expand(Xs + Es - Oct(u, Xs, Zs, Es, todd))
        check(d in (0, Es, 1) or sp.expand(d - 1) == 0 or sp.expand(d - Es) == 0, 'S146B: axis sides <= X + e')
# carriers: X_t + e_t - X_{t-1} - e_{t-1} >= n in the three cases (vertices and rays), W - g >= 1 (g <= n - 1, W >= 3n)
for cname, (todd, enew, verts, rays) in CASES.items():
    Xn = (nS + 1) * Xs + (nS if todd else 0)
    L_ = sp.expand(Xn + enew(Es) - Xs - Es - nS)
    check(all(ratnn(L_.subs({Xs: vx[0], Zs: vx[1], Es: vx[2]})) for vx in verts) and
          all(ratnn(sum(c_ * r_ for c_, r_ in zip([sp.diff(L_, s_) for s_ in (Xs, Zs, Es)], ry))) for ry in rays), f'S146B: A_{{t-1}} - A_t >= n ({cname})')
for nm, (g, a, b, *_r) in SL.items():
    if nm.startswith('C0'):
        check(nnpoly(sp.expand((3 * n - g - 1).subs(n, nS)), (pS,)) and all(nnpoly(sp.expand((n - s_ * x_).subs(n, nS)), (pS,)) for x_ in (a, b) for s_ in (1, -1)), f'S146B: carrier {nm}: W - g >= 1, |a|, |b| <= n')
# the cone step: D' = (W - g) D + c (a, b): D'_1 >= (W - g) A_{t-1} - n >= A_t; (W - g) D_1 (rho_t - rho_{t-1}) >= n (1 + rho_t),
# rho = W / A - 1, A_{t-1} - A_t >= n, D_1 >= A_{t-1}: (W - g) W n / A_t >= n W / A_t  (W - g >= 1)
Wg, At, Ad, D1s = sp.symbols('Wg At Ad D1s', positive=True)     # W - g = 1 + Wg', A_{t-1} = A_t + n + Ad, D_1 = A_{t-1} + D1s
Wv = sp.Symbol('Wv', positive=True)
lhs = (1 + Wg) * (At + nS + Ad + D1s) * (Wv / At - Wv / (At + nS + Ad))
rhs = nS * (Wv / At)
e_ = sp.together(lhs - rhs)
nu, de = sp.fraction(e_)
check(all(c >= 0 for c in sp.Poly(sp.expand(nu), Wg, At, Ad, D1s, Wv, pS).coeffs()) and all(c >= 0 for c in sp.Poly(sp.expand(de), Wg, At, Ad, D1s, Wv, pS).coeffs()), 'S146B: the cone step')
check(nb == 48, 'S146B: 48 base rows')
led.append(dict(id='S146-ROWS', status='ANALYTIC_PROOF', what='Lemma S146 (b): base (48 live rows) and step (entries by C1/FC, the cone kept by carriers)'))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_s141.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
