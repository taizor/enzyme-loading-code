"""v2.25: Lemma S138 and Proposition S139 (closed words that rise at tier 0, every T), independently of code/ (notes/S139.md).

    python3 review/verifiers/verify_s139.py

PROJ     Lemma S93 from the database: every single-variable letter maps KU -> KU, PU -> PU by (kappa, kp) -> (kappa, g kp +
         (a, b).kappa_perp); C0 keeps KP by (-kappa, (W - g) kp - (a, b).kappa_perp); FC (C1) enters KP from KU (PU); X and uT
         kill KP; no other level-2 entry. C1 (FC) acts on the U ratios as an X letter plus e_1 (e_2).
SIDED    h_t <= F_t (the sided bounds) for every start with h_0 <= F_0: every letter, every ray, both parities (no reduction
         to the two-term recursion); invariants Z >= 1, X - Z >= 1, X + Z = 2 Pi - 1.
DEAD2    the dead support (KP row dead at the cut) h^D_{L-1}(d) <= max_tau C_tau for every direction d (all 8 sign/order
         pieces): stops n_tau max(|v_1 - v_2|, F(v) + max v, F(-v) + max(-v)) (+ v_i for a C1/FC stop when the start lacks
         PU/KU), the carrier of ratio -(n + 1) as the chain (offset n max(-v)), ratios n - 1 and -1 dominated (upper-bound
         induction, no lower bound on the dead support needed), tau = 0 for a start without a KP row (G_0 <= n_0 |v_1 - v_2|).
STARTS   Lemma S138 (a), (d) at tier 0: the 23 two-variable first generators, ratios (exact row equations), split ratios for
         the starts 017, 018, 021, 022, h_0 <= F_0 on the 8 rays for n_0 >= 1, W >= 4 n_0 + 1 (from beta_0, RULE), starts
         without a KP row on the segment from (-n_0, n_0) to (n_0, -n_0); KP rows kp >= ||lead||_inf, KU kt >= |pt|, PU pt >= |kt|.
ALIVEKP  Lemma S138 (d): entries by FC / C1 (|g| <= n, |g| + |a| + |b| <= 2n + 1, |Y|_1 <= X + Z = 2 Pi - 1, W >= 2 n_s Pi_{s-1} + 2),
         carriers (W - g - |a| - |b| >= 1 for W >= 2 n): an alive KP row has kp >= ||lead||_inf.
KPPART   Step 3: q_k - |q_l1| - |q_l2| >= 0 for the 16 last generators with a KP part (region, both parities).
STEP1    Step 1: t_f - sum_parts F_{L-1}(-t_U) >= 0 on the region of lib/uparts.py at the cut L - 1 (lib/cut1.levels), for every
         pair except the 56 below (t_U = 0: t_f >= 0); split starts with one bound per part.
SPECIAL  the 56 pairs of the generators last-175, -181, -247, -255 with t_U != 0: alive words (t_f - F(-t_U) + l (q_k - ||q_l||_1)
         for every source of the KP row) and dead words (t_f >= C_tau, DEAD2 chains at the cut and in the tau variables).
COVERAGE 23 starts x 33 last generators = 759 pairs; 340 with t_U != 0, 56 special.
Writes review/out/ledger_s139.json.
"""
import gzip, itertools, json, os, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import core_d as K
import uparts as U
import deadparts as D
import cut1 as C1
import lev2 as L2

t00 = time.time()
led = []
n, W = K.n, K.W
db = K.load_db()
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
SL = K.singles(db)
cert = json.load(gzip.open(os.path.join(R_, 'certificates', 's139_cert.json.gz'), 'rt'))
uN = sp.Symbol('uN', nonnegative=True)


def nn(e, vs):
    e = sp.expand(e)
    return e == 0 or all(x >= 0 for x in sp.Poly(e, *vs).coeffs())


def sgn_fixed(e):
    """+1 / -1 / 0 if e(n = 1 + uN) has one sign for every uN >= 0"""
    e = sp.expand(e.subs(n, 1 + uN))
    if e == 0:
        return 0
    co = sp.Poly(e, uN).coeffs()
    if all(x >= 0 for x in co):
        return 1
    check(all(x <= 0 for x in co), f'sign of {e} fixed')
    return -1


# ---------------------------------------------------------------- PROJ (Lemma S93)
x = sp.symbols('x0:9')
kinds = {}
for nm, (g, a, b, M1, M2, rid) in SL.items():
    r = (sp.Matrix([list(x)]) * M2).applyfunc(sp.expand)
    img = lambda R: [R[0], R[1], sp.expand(g * R[2] + a * (-R[1]) + b * R[0])]
    exp = img(x[0:3]) + img(x[3:6]) + [0, 0, 0]
    kd = nm.split(':')[0]
    if kd == 'C0':
        exp[6:9] = [-x[6], -x[7], sp.expand((W - g) * x[8] - (a * (-x[7]) + b * x[6]))]
    elif kd == 'FC':
        exp[6:9] = [x[0], x[1], sp.expand(img(x[0:3])[2] + W * x[0])]
    elif kd == 'C1':
        exp[6:9] = [-x[3], -x[4], sp.expand(-img(x[3:6])[2] + W * x[4])]
    else:
        check(kd in ('X', 'uT'), f'PROJ: letter kind {nm}')
    check(all(sp.expand(r[i] - exp[i]) == 0 for i in range(9)), f'PROJ: Lemma S93 for {nm}')
    kinds[nm] = kd
Xl = {(sp.expand(g), sp.expand(a), sp.expand(b)) for nm, (g, a, b, *_r) in SL.items() if kinds[nm] in ('X', 'uT')}
for nm, (g, a, b, *_r) in SL.items():
    if kinds[nm] == 'C1':
        check((sp.expand(g), sp.expand(a - 1), sp.expand(b)) in Xl, f'PROJ: {nm} = X letter + e_1 on the U ratios')
    if kinds[nm] == 'FC':
        check((sp.expand(g), sp.expand(a), sp.expand(b - 1)) in Xl, f'PROJ: {nm} = X letter + e_2 on the U ratios')
check(len({SL[k][5] for k in SL}) == 28, 'PROJ: 28 single-variable letters')
led.append(dict(id='S93-PROJ', status='ANALYTIC_PROOF', what='Lemma S93 on the level-2 blocks of the 28 single-variable letters of the database; C1/FC = X + e_1/e_2 on the U ratios'))
print(f'PROJ ({time.time() - t00:.0f}s)', flush=True)


# ---------------------------------------------------------------- SIDED (direct propagation)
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
aS, Zs, Dx, Ps = sp.symbols('aS Zs Dx Ps', nonnegative=True)
nS = 1 + aS; Zv = 1 + Zs; Xv = Zv + 1 + Dx
nsd = 0
for todd in (False, True):
    Xn = (nS + 1) * Xv + (nS if todd else 0); Zn = (nS + 1) * Zv + (0 if todd else nS)
    check(nn(Zn - 1, (aS, Zs, Dx)) and nn(Xn - Zn - 1, (aS, Zs, Dx)), 'SIDED: invariants Z >= 1, X - Z >= 1')
    check(sp.expand(Xn + Zn - (2 * (nS + 1) * ((Xv + Zv + 1) / 2) - 1)) == 0, 'SIDED: X + Z = 2 Pi - 1 (step)')
    for nm, (g, a, b, *_r) in SL.items():
        gg, aa, bb = (sp.expand(e.subs(n, nS)) for e in (g, a, b))
        sg = sgn_fixed(g) or 1
        for r in RAYS:
            term = r[0] * aa + r[1] * bb + sg * gg * Fs(not todd, Xv, Zv, (sg * r[0], sg * r[1]))
            check(nn(Fs(todd, Xn, Zn, r) - term, (aS, Zs, Dx)), f'SIDED: {nm} on {r}')
            nsd += 1
check(2 * 2 - 1 == 3, 'SIDED: base X_0 + Z_0 = 2 n_0 + 1 = 2 Pi_0 - 1')
led.append(dict(id='S138-SIDED', status='ANALYTIC_PROOF', what=f'h_t <= F_t propagated by every letter ({nsd} letter-ray inequalities) from any start with h_0 <= F_0 (Lemma S138 (b))'))
print(f'SIDED ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- DEAD2 (the dead support, every direction)
mS, Dl, xs, zs, bS = sp.symbols('mS Dl xs zs bS', nonnegative=True)
VD = (aS, mS, Dl, xs, zs, bS)
cnt = 0
for s1, s2, big in itertools.product((1, -1), (1, -1), (0, 1)):
    m1, m2 = (mS + Dl, mS) if big == 0 else (mS, mS + Dl)
    v = ((s1, m1), (s2, m2), big)
    vv = (s1 * m1, s2 * m2)
    for prevodd in (False, True):
        Xq, Zq = 2 + zs + xs, 1 + zs                   # X >= Z + 1, Z >= 1 (so X >= 2)
        Fv = lambda w: L2.fside(w, Xq, Zq, prevodd)
        for mv, dv in ((2, 1), (5, 3)):                 # fside = F on the piece (both linear in the magnitudes: 2 points)
            num = {mS: mv, Dl: dv}
            vn = (int(vv[0].subs(num)), int(vv[1].subs(num)))
            check(sp.expand(Fv(v).subs(num) - Fs(prevodd, Xq, Zq, vn)) == 0, 'DEAD2: fside = F on the piece')
        stop = [sp.expand(nS * e) for e in L2.stopvals(v, Xq, Zq, prevodd)]
        mxv, mxm = L2.vmax(v), L2.vmax(L2.neg(v))
        check(nn(L2.vdiff(v) - (vv[0] - vv[1]), VD) and nn(L2.vdiff(v) + (vv[0] - vv[1]), VD), 'DEAD2: vdiff >= |v_1 - v_2|')
        for nm, (g, a, b, *_r) in SL.items():
            gg, aa, bb = (sp.expand(e.subs(n, nS)) for e in (g, a, b))
            sg = sgn_fixed(g)
            lin = vv[0] * aa + vv[1] * bb
            if kinds[nm] in ('X', 'uT', 'C1', 'FC'):            # a stop (C1 / FC: dead only without PU / KU)
                FF = 0 if sg == 0 else sg * gg * Fv(v if sg > 0 else L2.neg(v))
                if kinds[nm] in ('X', 'uT'):
                    check(any(nn(st - lin - FF, VD) for st in stop), f'DEAD2: X letter {nm} below the stop')
                else:
                    oi = 0 if kinds[nm] == 'C1' else 1
                    st2 = [sp.expand(nS * e) for e in L2.stopvals(v, Xq, Zq, prevodd, oi)]
                    check(any(nn(st - lin - FF, VD) for st in st2), f'DEAD2: {nm} below the stop with offset')
            else:                                               # C0 carriers
                if sp.expand(g - (n - 1)) == 0:                 # G_{t-1} <= h_{t-1} <= F_{t-1}
                    check(any(nn(st - lin - (nS - 1) * Fv(v), VD) for st in stop), f'DEAD2: carrier {nm} (ratio n - 1) below the stop')
                elif sp.expand(g + n + 1) == 0:                 # the chain: offset <= n max(-v)
                    check(nn(nS * mxm - lin, VD), f'DEAD2: carrier {nm} (ratio -(n + 1)) offset <= n max(-v)')
                else:
                    check(sp.expand(g + 1) == 0, 'DEAD2: ratios n - 1, -(n + 1), -1 only')
                    # B = B_{t-1}(-v); B >= max v: below the chain (n + 1) B + n max(-v); B <= max v: below the stop
                    check(nn((nS + 1) * (mxv + bS) + nS * mxm - (lin + mxv + bS), VD), f'DEAD2: carrier {nm} (ratio -1), chain case')
                    check(any(nn(st - (lin + mxv - bS), VD) for st in stop), f'DEAD2: carrier {nm} (ratio -1), stop case')
            cnt += 1
# tau = 0: Y_0 = (s, -s), |s| <= n_0: v.Y_0 = s (v_1 - v_2) <= n_0 |v_1 - v_2| (linear in s, the endpoints)
for s1, s2, big in itertools.product((1, -1), (1, -1), (0, 1)):
    m1, m2 = (mS + Dl, mS) if big == 0 else (mS, mS + Dl)
    v = ((s1, m1), (s2, m2), big)
    for sv in (1, -1):
        check(nn(nS * L2.vdiff(v) - sv * nS * (s1 * m1 - s2 * m2), VD), 'DEAD2: G_0 <= n_0 |v_1 - v_2|')
# chain closed form (generic symbols): one step of the carrier -(n + 1) from tier j - 1 to j
Lm, Es, Eo, nt, Sx, P_, N_ = sp.symbols('Lm Es Eo nt Sx P_ N_')
for same in (True, False):
    prev = Lm * Sx + Es * N_ + Eo * P_
    new = (nt + 1) * prev + nt * (N_ if same else P_)
    Es2, Eo2 = ((nt + 1) * Es + nt, (nt + 1) * Eo) if same else ((nt + 1) * Es, (nt + 1) * Eo + nt)
    check(sp.expand(new - ((nt + 1) * Lm * Sx + Es2 * N_ + Eo2 * P_)) == 0, 'DEAD2: chain closed form')
led.append(dict(id='S139-DEAD2', status='ANALYTIC_PROOF', what=f'dead support bound for every direction ({cnt} letter checks): stops, chain, dominated carriers, C1/FC stops with offset, tau = 0'))
print(f'DEAD2 ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- STARTS (Lemma S138 (a), (d) at tier 0)
ST = L2.starts(db, gc)
CO = L2.lastcols(db, gc)
check(len(CO) == 33, f'COVERAGE: 33 last generators with a level-2 column ({len(CO)})')
n0 = L2.n0s
lam = (W - n0 + 1) / (W * n0)
RATIO = {'first-013': (1 - n0, n0), 'first-014': (n0 + 1, -n0), 'first-015': (-n0, n0), 'first-016': (n0, -n0),
         'first-019': (0, 0), 'first-020': (-n0, n0), 'first-023': (0, 0), 'first-024': (n0, -n0), 'first-040': (0, 0),
         'first-041': (-n0, n0), 'first-042': (0, 0), 'first-043': (n0, -n0), 'first-046': (-n0, n0 + 1),
         'first-047': (n0, 1 - n0), 'first-048': (-n0, n0), 'first-049': (n0, -n0),
         'first-027': ((-(W * n0 - W + 2 * n0 - 1)) / (W + 2), (W * n0 + W + 2 * n0 + 1) / (W + 2)),
         'first-028': ((W * n0 + W + 2 * n0 + 1) / (W + 2), (-(W * n0 - W + 2 * n0 - 1)) / (W + 2)),
         'first-017': {'KU': ((1 - lam) * n0, -(1 - lam) * n0), 'PU': (1, 0)},
         'first-018': {'KU': (0, 1), 'PU': (-(1 - lam) * n0, (1 - lam) * n0)},
         'first-021': {'KU': (-n0, n0 + 1), 'PU': (1, 0)}, 'first-022': {'KU': (0, 1), 'PU': (n0 + 1, -n0)}}
a0, vW = sp.symbols('a0 vW', nonnegative=True)
SUB = {n0: 1 + a0, W: 4 * (1 + a0) + 1 + vW}                 # n_0 >= 1, W >= 4 n_0 + 1


def nnrat(e):
    nu, de = sp.fraction(sp.together(sp.sympify(e).subs(SUB)))
    nu, de = sp.expand(nu), sp.expand(de)
    if nu == 0:
        return True
    pn, pd = sp.Poly(nu, a0, vW).coeffs(), sp.Poly(de, a0, vW).coeffs()
    return (all(c >= 0 for c in pn) and all(c >= 0 for c in pd)) or (all(c <= 0 for c in pn) and all(c <= 0 for c in pd))


# W >= 4 n_0 + 1: W + 1 > beta_0 >= 3 n_0 M_0 (S137-RULE, Pi_{-1} = 1) and M_0 = pr(1, L - 1) >= 4 for L >= 3
check(nn(3 * nS * 4 - 1 - (4 * nS + 1), (aS,)), 'STARTS: W >= 12 n_0 - 1 >= 4 n_0 + 1')
check(set(ST) == set(RATIO) | {'first-061'} and len(ST) == 23, 'STARTS: the 23 two-variable first generators')
check(ST['first-061'] == {'KU': None, 'PU': None, 'KP': (0, 0, 1)}, 'STARTS: first-061 is the KP row (0, 0, 1)')
nst = 0
for s, st in ST.items():
    for nm in ('KU', 'PU'):
        if st[nm] is None:
            continue
        kt, pt, kp = st[nm]
        Y = RATIO[s][nm] if isinstance(RATIO[s], dict) else RATIO[s]
        p = L2.perp(st[nm])
        check(sp.simplify(p[0] * Y[0] + p[1] * Y[1] - kp) == 0, f'STARTS: ratio of {s} {nm}')
        for r in RAYS:
            check(nnrat(Fs(False, n0 + 1, n0, r) - r[0] * Y[0] - r[1] * Y[1]), f'STARTS: h_0 <= F_0 for {s} {nm} on {r}')
            nst += 1
        if st['KP'] is None:
            check(sp.simplify(Y[0] + Y[1]) == 0 and nnrat(n0 - Y[0]) and nnrat(n0 + Y[0]), f'STARTS: {s} (no KP row) on the segment')
        lead, oth = (kt, pt) if nm == 'KU' else (pt, kt)
        check(nnrat(lead - 1) and nnrat(lead - oth) and nnrat(lead + oth), f'STARTS: {nm} lead of {s} dominant and >= 1')
    if st['KU'] is not None and st['PU'] is not None and not isinstance(RATIO[s], dict):
        pass                                                 # one common ratio (checked for both rows above)
    if st['KP'] is not None:
        kt, pt, kp = st['KP']
        check(all(nnrat(kp - e) for e in (kt, -kt, pt, -pt)) and nnrat(kp - 1), f'STARTS: KP row of {s}: kp >= ||lead||, kp >= 1')
    for nmx, ell in L2.kp_sources(st):                     # l <= ||lead||_inf of the KP row from that source, l >= 0
        if nmx == 'start':
            kt, pt, _ = st['KP']
            check((ell == kt or ell == -pt) and nnrat(ell), f'STARTS: source bound of {s}')
        else:
            row = st['KU'] if nmx == 'FC' else st['PU']
            check(nmx in ('FC', 'C1') and row is not None and ell == (row[0] if nmx == 'FC' else row[1]) and nnrat(ell), f'STARTS: source bound of {s} ({nmx})')
check(all(isinstance(RATIO[s], dict) == (s in L2.SPLIT) for s in RATIO), 'STARTS: the split starts')
led.append(dict(id='S138-STARTS', status='ANALYTIC_PROOF', what=f'Lemma S138 (a): ratios of the 23 starts (4 split), h_0 <= F_0 ({nst} ray checks, n_0 >= 1, W >= 4 n_0 + 1); segment for starts without KP; lead and KP row bounds'))
print(f'STARTS ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- ALIVEKP (Lemma S138 (d))
for nm, (g, a, b, *_r) in SL.items():
    if kinds[nm] in ('FC', 'C1'):
        check(all(nn(sp.expand((n - sg_ * g).subs(n, nS)), (aS,)) for sg_ in (1, -1)) and
              all(nn(sp.expand((2 * n + 1 - s0 * g - s1 * a - s2 * b).subs(n, nS)), (aS,)) for s0 in (1, -1) for s1 in (1, -1) for s2 in (1, -1)),
              f'ALIVEKP: entry letter {nm}: |g| <= n, |g| + |a| + |b| <= 2n + 1')
    if kinds[nm] == 'C0':
        check(all(nn(sp.expand((3 * n - g - s1 * a - s2 * b - 1).subs(n, nS)), (aS,)) for s1 in (1, -1) for s2 in (1, -1)) and
              nn(sp.expand((3 * n - g).subs(n, nS)), (aS,)), f'ALIVEKP: carrier {nm}: W - g - |a| - |b| >= 1, W - g >= 0 for W >= 3n')
# |Y'|_1 <= |g| (2 Pi - 1) + |a| + |b| <= |g| (2 Pi - 2) + 2n + 1 <= 2 n Pi + 1 (linear in |g| in [0, n])
for gv in (0, nS):
    check(nn(2 * nS * (2 + Ps) + 1 - (gv * (2 * (2 + Ps) - 1) + 2 * nS + 1 - gv), (aS, Ps)), 'ALIVEKP: |Y\'|_1 <= 2 n Pi + 1 after the entry letter')
for todd in (False, True):
    for r in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
        check(nn(Xv + Zv - Fs(todd, Xv, Zv, r), (Zs, Dx)), 'ALIVEKP: F_t on the diagonals <= X + Z = 2 Pi - 1')
Pq, Mq = sp.symbols('Pq Mq', nonnegative=True)
check(nn(3 * nS * (2 + Pq) * (2 + Mq) - 1 - (2 * nS * (2 + Pq) + 2), (aS, Pq, Mq)), 'ALIVEKP: W >= 2 n_1 Pi_0 + 2 (s = 1, M >= 2)')
check(nn(3 * nS * (4 + Pq) * (1 + Mq) - 1 - (2 * nS * (4 + Pq) + 2), (aS, Pq, Mq)), 'ALIVEKP: W >= 2 n_s Pi_{s-1} + 2 (s >= 2, Pi >= 4)')
led.append(dict(id='S138-ALIVEKP', status='ANALYTIC_PROOF', what='Lemma S138 (d): an alive KP row at the cut has kp >= ||lead||_inf > 0 (start rows, FC/C1 entries with |Y|_1 <= 2 Pi - 1 and W >= 2 n_s Pi_{s-1} + 2, carriers with W >= 3 n)'))
print(f'ALIVEKP ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- region certificates
base = (1 + U.A, 1 + U.B, 1 + U.C)
base2 = (1 + D.A2, 1 + D.B2, 1 + D.C2)


def chk(F, gens, mult):
    return isinstance(mult, list) and all(0 <= k < len(gens) for k, _, _ in mult) and U.check_mult(F, gens, [tuple(m) for m in mult])


REG = {}
for todd in (0, 1):
    f = U.forms(*base, todd)
    _, (X3, Z3, P3) = C1.levels(f, base[0], base[1], todd)
    REG[todd] = (f, (lambda f_: (lambda e: L2.to_region(e, base[1], base[2], f_['fW'], f_['n0'], U.one)))(f), X3, Z3)
nkp = 0
for g, col in CO.items():
    if any(e != 0 for e in col[6:9]):
        for todd in (0, 1):
            f, cv, X3, Z3 = REG[todd]
            check(g in cert['kp'] and chk(cv(col[8]) - U.absp(cv(col[6])) - U.absp(cv(col[7])), U.generators(f['G'], []), cert['kp'][g][todd]), f'KPPART: {g}')
        nkp += 1
check(nkp == 16, 'KPPART: 16 generators with a KP part')
led.append(dict(id='S139-KPPART', status='ANALYTIC_PROOF', what='Step 3: q_k >= ||q_l||_1 for the 16 last generators with a KP part (both parities)'))
print(f'KPPART ({time.time() - t00:.0f}s)', flush=True)
SPEC = {'last-175', 'last-181', 'last-247', 'last-255'}
n1 = nsp = ntu = 0
seen = set()
for s, st in ST.items():
    for g, col in CO.items():
        tf, tU, ql, qk = L2.pair(st, col, s in L2.SPLIT)
        ntu += bool(tU)
        if g in SPEC and tU:
            check(len(tU) == 1, 'SPECIAL: one U part')
            rec = cert['sp'].get(f'{s}|{g}')
            check(rec is not None, f'COVERAGE: certificate of the special pair {s} {g}')
            tau0 = st['KP'] is None
            oi = 0 if st['PU'] is None else (1 if st['KU'] is None else None)
            k = 0
            for todd in (0, 1):
                f, cv, X3, Z3 = REG[todd]
                q = cv(qk) - U.absp(cv(ql[0])) - U.absp(cv(ql[1]))
                pcs = L2.pieces_nd(-cv(tU[0][0]), -cv(tU[0][1]), X3, Z3, todd)
                srcs = L2.kp_sources(st)
                check(len(rec['alive'][todd]) == len(srcs), 'SPECIAL: KP sources')
                for (nmx, ell), cl in zip(srcs, rec['alive'][todd]):
                    for (_, bnd, pc), m in zip(pcs, cl):
                        check(chk(cv(tf) - bnd + cv(ell) * q, U.generators(f['G'], pc), m), f'SPECIAL: alive {s} {g} {nmx}')
                u1, u2 = cv(tU[0][0]), cv(tU[0][1])
                for (_, v, pc), cl in zip(L2.dpieces(-u1, -u2), rec['dead'][k]):
                    ch = L2.dead_chains_cut(f, base[0], base[1], todd, v, tau0, oi)
                    check(len(ch) == len(cl), 'SPECIAL: chains')
                    for (nmC, C), m in zip(ch, cl):
                        check(chk(cv(tf) - C, U.generators(f['G'], pc), m), f'SPECIAL: dead {s} {g} {nmC}')
                k += 1
                for tauodd in (0, 1):
                    f2 = D.tau_forms(*base2, todd, tauodd)
                    cv2 = lambda e: L2.to_tau(e, base2[1], base2[2], f2['fW'], f2['n0'])
                    w1, w2 = cv2(tU[0][0]), cv2(tU[0][1])
                    for (_, v, pc), cl in zip(L2.dpieces(-w1, -w2), rec['dead'][k]):
                        ch = L2.dead_chains_tau(f2, base2[0], base2[1], todd, tauodd, v, oi)
                        check(len(ch) == len(cl), 'SPECIAL: chains (tau)')
                        for (nmC, C), m in zip(ch, cl):
                            check(chk(cv2(tf) - C, D.generators2(f2['G'], pc), m), f'SPECIAL: dead {s} {g} {nmC}')
                    k += 1
            nsp += 1
            continue
        key = f'{tf}|{tU}'
        if key in seen:
            n1 += 1
            continue
        rec = cert['s1'].get(key)
        check(rec is not None, f'COVERAGE: Step 1 certificate of {s} {g}')
        for todd in (0, 1):
            f, cv, X3, Z3 = REG[todd]
            parts = [L2.pieces_nd(-cv(t[0]), -cv(t[1]), X3, Z3, todd) for t in tU]
            combos = list(itertools.product(*parts))
            check(len(combos) == len(rec[todd]), 'STEP1: pieces')
            for cb, m in zip(combos, rec[todd]):
                check(chk(cv(tf) - sum((b_ for _, b_, _ in cb), 0 * U.one), U.generators(f['G'], [x_ for _, _, c_ in cb for x_ in c_]), m), f'STEP1: {s} {g}')
        seen.add(key)
        n1 += 1
check(n1 + nsp == 759 and nsp == 56 and ntu == 340, f'COVERAGE: 759 pairs ({n1} + {nsp}), {ntu} with t_U != 0')
led.append(dict(id='S139-STEP1', status='ANALYTIC_PROOF', what=f'Step 1: {n1} pairs ({len(seen)} distinct) have t_f >= sum F_{{L-1}}(-t_U) on the region (no compensation needed)'))
led.append(dict(id='S139-SPECIAL', status='ANALYTIC_PROOF', what='Steps 2, 3: the 56 pairs of last-175, -181, -247, -255: alive words for every KP source, dead words by the DEAD2 chains (cut and tau variables)'))
led.append(dict(id='S139-COVERAGE', status='ANALYTIC_PROOF', what='23 starts x 33 level-2 last generators = 759 pairs; 340 with t_U != 0, of which 56 special'))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_s139.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
