"""v2.27: Lemma S95, Propositions S96, S97 (the bounce class, Theorem S98), independently of code/ (notes/BOUNCE.md).

    python3 review/verifiers/verify_bounce.py

S94      the empty letter (the zero-variable middle letter from level 2 to level 1, database) maps the leads KU.kt, KU.pt, PU.kt,
         PU.pt onto the block K.d_1, K.d_2, P.q_1, P.q_2 of level 1 with weight 1 and has no other entry between the two levels.
S95      (a) the 144 rise generators map the block to the leads by s I, s in {0, W + 1, W + n + 1, W - n + 1} (s >= 0 for W >= n);
         (b) every single-variable letter maps the block rows of level 1 into the block by a scalar s >= 0 (W >= 3n) and has no
         other entry in those rows; (c) every single-variable letter has unit columns at the leads at level 2.
S96      (F_L): for the 42 lead tuples of v R (144 rise generators), every lead is a U term plus a K (or P) term. U terms: C + u.y with
         C - max(|u_1|, |u_2|)(2 Pi - 1) >= 0 (h(u) <= max|u_i| (X + Z) on the diagonals, X + Z = 2 Pi - 1: closed starts by the
         sided bounds, open starts by the octagon S146-OCT), with n = n_j, Pi = Pi_{j-1} >= 2, W = 6 n Pi - 1 + w (W > beta_j - 1 >=
         3 n Pi M - 1, M >= 2 for j <= L - 2: S137-RULE). K terms: (alpha D_1 + gamma_0 c, alpha D_2 + gamma_1 c) with the same
         alpha >= W - n + 1 >= 2n + 1 (W >= 3n) and |gamma_0| + |gamma_1| <= 2n + 1; with D_1 - |D_2| >= |c| = 1 (S136-BOXE closed,
         S141-ROWS open) or c = 0, D_2 = 0 (u_K, kept by carriers) the K term is dominated. P terms mirrored. First letters at level 2:
         S138-STARTS (closed), S140 STARTS (open).
S97      (F_R): for every rise generator and s = +-1, psi = R[Kk] - s R[Kp]: no PU row, KU row A (1, -s, z_0), A >= 0, |A z_0| <=
         (2n + 1) A; KP row kp >= |kt|, |pt| (W >= 3n); P inequalities mirrored. Pairing with the 33 last generators into level 2:
         KU kt - |pt| - |kp| ((2 n_j + 2) M - 1) >= 0 (PU mirrored) and KP kp - |kt| - |pt| >= 0 at W = n_j M (4 n_L + 5) - 2 + w
         (beta_j >= n_j M_j (Pi_{j-1}(n_L + 1) + 1), Pi_{j-1} >= 4 for j >= 2); the 42 last generators into level 1 have dominated
         blocks for W >= 3 n_L. The chain bound |z| <= (2 n_j + 2) M - 1 is S140-LETTERS; the KP row keeps kp >= ||lead|| (entry
         FC: q = W + z' >= 1 since W >= (2 n_j + 2) M; carriers W >= 3m).
Writes review/out/ledger_bounce.json.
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
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
GM = set(gc['types']['mid']['generators'])
SL = K.singles(db)
BL = ['100100', '100010', '010100', '010010']      # Kk, Kp, Pk, Pp at level 1
LD = ['101101', '101011', '011101', '011011']      # KU.kt, KU.pt, PU.kt, PU.pt at level 2
pS, PP, wS, qS, mS = sp.symbols('pS PP wS qS mS', nonnegative=True)


def nn(e, vs):
    e = sp.expand(e)
    return e == 0 or all(c >= 0 for c in sp.Poly(e, *vs).coeffs())


def absb(e, vs):
    """|e| if its sign is fixed on the domain, else the polynomial with absolute coefficients (an upper bound)"""
    e = sp.expand(e)
    if e == 0:
        return sp.Integer(0)
    P = sp.Poly(e, *vs)
    if all(c >= 0 for c in P.coeffs()):
        return e
    if all(c <= 0 for c in P.coeffs()):
        return -e
    return sum(abs(c) * sp.Mul(*[v ** k for v, k in zip(vs, m)]) for m, c in P.terms())


# ---------------------------------------------------------------- S94
empty = [r for r in db['types']['mid'] if K.ncols(r) == 0 and any(a in K.L2 and b in K.L1 for a, b in K.s53(r))]
check(len(empty) == 1, 'S94: one empty letter')
E0 = K.s53(empty[0])
cross = {(a, b): v for (a, b), v in E0.items() if (a in K.L2 and b in K.L1) or (a in K.L1 and b in K.L2)}
check(cross == {(LD[i], BL[i]): 1 for i in range(4)}, 'S94: the empty letter is the 0/1 map of the leads onto the block')
led.append(dict(id='S94-EMPTY', status='ANALYTIC_PROOF', what='Lemma S94 / S95 (d): the empty letter maps KU.kt, KU.pt, PU.kt, PU.pt onto K.d1, K.d2, P.q1, P.q2 with weight 1, nothing else between the levels'))

# ---------------------------------------------------------------- S95
rises = []
for r in db['types']['mid']:
    if r['id'] in GM and K.ncols(r) == 2:
        E = K.s53(r)
        if any((x, y) in E for x in K.L1 for y in K.L2):
            rises.append((r['id'], E))
check(len(rises) == 144, 'S95: 144 rise generators')
sv = set()
for rid, E in rises:
    Mb = sp.Matrix(4, 4, lambda i, j: sp.expand(sp.sympify(E.get((BL[i], LD[j]), 0))))
    s_ = Mb[0, 0]
    check((Mb - s_ * sp.eye(4)).is_zero_matrix, f'S95 (a): {rid} maps the block to the leads by s I')
    sv.add(s_)
check(sv <= {0, W + 1, W + n + 1, W - n + 1}, f'S95 (a): s values {sv}')
for nm, (g, a, b, M1, M2, rid) in SL.items():
    idx = [K.L1.index(x) for x in BL]
    sub = M1.extract(idx, list(range(9)))                       # block rows of level 1
    s_ = sp.expand(sub[0, idx[0]])
    want = sp.zeros(4, 9)
    for i, k in enumerate(idx):
        want[i, k] = s_
    check((sub - want).applyfunc(sp.expand).is_zero_matrix, f'S95 (b): {nm} maps the block rows into the block by a scalar')
    check(nn(sp.expand(s_.subs(W, 3 * n + wS).subs(n, 1 + pS)), (pS, wS)), f'S95 (b): s >= 0 for {nm} (W >= 3n)')
    lidx = [K.L2.index(x) for x in LD]
    for k in lidx:
        col = M2[:, k]
        want = sp.zeros(9, 1); want[k] = 1
        check((col - want).applyfunc(sp.expand).is_zero_matrix, f'S95 (c): unit column of {nm} at the lead {K.L2[k]}')
led.append(dict(id='S95-IDS', status='ANALYTIC_PROOF', what=f'Lemma S95 (a)-(c): 144 rise generators (s in {sorted(map(str, sv))}), 28 single-variable letters at both levels'))
print(f'S94, S95 ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- S96
v = sp.symbols('f y1 y2 c D1 D2 pp Q1 Q2')
forms = set()
for rid, E in rises:
    M_ = sp.Matrix(9, 9, lambda i, j: sp.sympify(E.get((K.L1[i], K.L2[j]), 0)))
    l = (sp.Matrix([list(v)]) * M_).applyfunc(sp.expand)
    forms.add((l[0], l[1], l[3], l[4]))
VS = (pS, PP, wS)
SUB = {n: 1 + pS}
Wb = 6 * (1 + pS) * (2 + PP) - 2 + wS
Dg = 2 * (2 + PP) - 1
nu = 0
for kt, pt, pkt, ppt in sorted(forms, key=str):
    for lead, oth in ((kt, pt), (ppt, pkt)):
        for s in (1, -1):
            e = sp.expand(lead - s * oth)
            C = e.coeff(v[0]); u1, u2 = e.coeff(v[1]), e.coeff(v[2])
            Cs, u1s, u2s = (sp.expand(x.subs(W, Wb).subs(SUB)) for x in (C, u1, u2))
            mx = [absb(u1s, VS), absb(u2s, VS)]
            check(all(nn(Cs - m_ * Dg, VS) for m_ in mx), f'S96: U term {lead} - {s} ({oth})')
            nu += 1
    # K terms of the KU leads and P terms of the PU leads
    a1, a2 = sp.expand(kt.coeff(v[4])), sp.expand(pt.coeff(v[5]))
    check(kt.coeff(v[5]) == 0 and pt.coeff(v[4]) == 0 and sp.expand(a1 - a2) == 0 and all(kt.coeff(x) == 0 and pt.coeff(x) == 0 for x in v[6:9]), 'S96: K terms (alpha D_1 + gamma_0 c, alpha D_2 + gamma_1 c), no P term')
    b1, b2 = sp.expand(ppt.coeff(v[8])), sp.expand(pkt.coeff(v[7]))
    check(ppt.coeff(v[7]) == 0 and pkt.coeff(v[8]) == 0 and sp.expand(b1 - b2) == 0 and all(ppt.coeff(x) == 0 and pkt.coeff(x) == 0 for x in v[3:6]), 'S96: P terms mirrored, no K term')
    for al, g0, g1 in ((a1, kt.coeff(v[3]), pt.coeff(v[3])), (b1, ppt.coeff(v[6]), pkt.coeff(v[6]))):
        if al == 0 and g0 == 0 and g1 == 0:
            continue
        W3 = 3 * (1 + pS) + wS
        als = sp.expand(al.subs(W, W3).subs(SUB))
        check(nn(als - (2 * (1 + pS) + 1), (pS, wS)), 'S96: alpha >= 2n + 1 for W >= 3n')
        check(nn(2 * (1 + pS) + 1 - absb(sp.expand(g0.subs(W, W3).subs(SUB)), (pS, wS)) - absb(sp.expand(g1.subs(W, W3).subs(SUB)), (pS, wS)), (pS, wS)), 'S96: |gamma_0| + |gamma_1| <= 2n + 1')
led.append(dict(id='S96-FL', status='ANALYTIC_PROOF', what=f'Proposition S96 (F_L): {len(forms)} lead tuples, {nu} U-term conditions at W >= 6 n Pi - 2, K/P terms dominated (alpha >= 2n + 1 >= |gamma_0| + |gamma_1|)'))
print(f'S96 ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- S96: the facts the U and K/P terms use
# (i) diagonal support: every letter maps y -> g y + (a, b) with |g| <= n + 1, |g| + |a| + |b| <= 2n + 1, so
#     m = max_diag h satisfies m' <= |g| m + |a| + |b| <= (n + 1) m + n for m >= 1; with m_0 <= 2 n_0 + 1, m_{j-1} <= 2 Pi - 1,
#     and ||y||_1 = max_diag u.y <= m, |u.y| <= max|u_i| ||y||_1.
pn, wn, mm = sp.symbols('pn wn mm', nonnegative=True)
for nm, (g, a, b, M1, M2, rid) in SL.items():
    gs, as_, bs = (sp.expand(x.subs(n, 1 + pn)) for x in (g, a, b))
    ag = absb(gs, (pn,))
    check(nn(2 + pn - ag, (pn,)) and nn(2 * (1 + pn) + 1 - ag - absb(as_, (pn,)) - absb(bs, (pn,)), (pn,)), f'S96 (i): |g| <= n + 1, |g| + |a| + |b| <= 2n + 1 for {nm}')
    U = (sp.Matrix([list(sp.symbols('f y1 y2'))] ) * M1.extract([0, 1, 2], [0, 1, 2])).applyfunc(sp.expand)
    f_, y1_, y2_ = sp.symbols('f y1 y2')
    check(sp.expand(U[0] - f_) == 0 and sp.expand(U[1] - g * y1_ - a * f_) == 0 and sp.expand(U[2] - g * y2_ - b * f_) == 0, f'S96 (i): U map of {nm} is y -> g y + (a, b)')
check(nn(((2 + pn) * (1 + mm) + (1 + pn)) - ((2 + pn) * mm + 2 * (1 + pn) + 1), (pn, mm)), 'S96 (i): (n + 1)(m - 1) + 2n + 1 <= (n + 1) m + n, m >= 1')
# starts at level 1: closed first generators (row 001001) and open two-variable generators (row 000000), ||f y||_1 <= (2 n_0 + 1) f
GF = set(gc['types']['first']['generators'])
nst = 0
STK = []
for typ, rowst, gens, nc in (('first', '001001', GF, 1), ('mid', '000000', GM, 2)):
    for r in db['types'][typ]:
        if r['id'] not in gens or K.ncols(r) != nc:
            continue
        E = K.s53(r)
        row = [sp.expand(sp.sympify(E.get((rowst, x), 0))) for x in K.L1]
        if all(e == 0 for e in row):
            continue
        Wo = 4 * n + wn if typ == 'mid' else n + wn
        rs = [sp.expand(e.subs(W, Wo).subs(n, 1 + pn)) for e in row]
        check(nn(rs[0], (pn, wn)), f'S96: start {r["id"]} has f >= 0')
        check(nn((2 * (1 + pn) + 1) * rs[0] - absb(rs[1], (pn, wn)) - absb(rs[2], (pn, wn)), (pn, wn)), f'S96: start {r["id"]}: ||f y||_1 <= (2 n_0 + 1) f')
        STK.append((r['id'], typ, row))
        nst += 1
# (ii) the K and P rows: every letter kills them, replaces them by an entry (c = f, D = y' + W f e_1, y' the new U ratio),
#      or is a carrier (c -> -c, D -> (W - g) D + c (o_1, o_2), |o_1| + |o_2| <= 2n, W - g >= W - n + 1); P mirrored.
fv = sp.symbols('f y1 y2 c D1 D2 pp Q1 Q2')
ncar = nent = 0
CAR, ENT = set(), set()
for nm, (g, a, b, M1, M2, rid) in SL.items():
    o = (sp.Matrix([list(fv)]) * M1).applyfunc(sp.expand)
    for part, (ci, i1, i2), wdir in (('K', (3, 4, 5), 0), ('P', (6, 8, 7), 1)):
        cc_, d1, d2 = o[ci], o[i1], o[i2]                    # P: (p, Q2, Q1): Q2 the main coordinate
        src = [fv[ci], fv[i1], fv[i2]]
        if cc_ == 0 and d1 == 0 and d2 == 0:
            continue
        u1, u2 = (o[1], o[2]) if part == 'K' else (o[2], o[1])
        if sp.expand(cc_ - fv[0]) == 0:                       # entry
            check(sp.expand(d1 - W * fv[0] - u1) == 0 and sp.expand(d2 - u2) == 0, f'S96 (ii): {part} entry of {nm} is (f, y\' + W f e)')
            nent += 1; ENT.add((rid, part))
            continue
        check(sp.expand(cc_ + src[0]) == 0, f'S96 (ii): {part} carrier {nm}: c -> -c')
        k1 = sp.expand(d1.coeff(src[1])); k2 = sp.expand(d2.coeff(src[2]))
        o1 = sp.expand(d1 - k1 * src[1]); o2 = sp.expand(d2 - k2 * src[2])
        check(sp.expand(k1 - k2) == 0 and sp.expand(o1 - o1.coeff(src[0]) * src[0]) == 0 and sp.expand(o2 - o2.coeff(src[0]) * src[0]) == 0, f'S96 (ii): {part} carrier {nm}: D -> k D + c o')
        ks = sp.expand(k1.subs(W, 3 * n + wn).subs(n, 1 + pn))
        oo = absb(sp.expand(o1.coeff(src[0]).subs(n, 1 + pn)), (pn,)) + absb(sp.expand(o2.coeff(src[0]).subs(n, 1 + pn)), (pn,))
        check(nn(ks - oo - 1, (pn, wn)), f'S96 (ii): {part} carrier {nm}: (W - g) - |o_1| - |o_2| >= 1 for W >= 3n, so e >= f stays')
        ncar += 1; CAR.add((rid, part))
check(len(CAR) == 14 and len(ENT) == 14, f'S96 (ii): 7 carriers and 7 entries for each of K and P ({len(CAR)}, {len(ENT)})')
# entry and open starts: e = D_1 - |D_2| >= c = f; closed starts D = y + W e_1 (or c = 0, D = (lambda, 0))
for rid_, typ, row in STK:
    for part, (ci, i1, i2), (u1i, u2i) in (('K', (3, 4, 5), (1, 2)), ('P', (6, 8, 7), (2, 1))):
        cc_, d1, d2 = row[ci], row[i1], row[i2]
        if cc_ == 0 and d1 == 0 and d2 == 0:
            continue
        if cc_ == 0:
            check(d2 == 0 and nn(sp.expand(d1.subs(n, 1 + pn)), (pn,)), f'S96 (ii): start {rid_} {part} row (0, lambda, 0)')
            continue
        check(sp.expand(cc_ - row[0]) == 0, f'S96 (ii): start {rid_} {part} row has c = f')
        if typ == 'first':
            check(sp.expand(d1 - W * row[0] - row[u1i]) == 0 and sp.expand(d2 - row[u2i]) == 0, f'S96 (ii): start {rid_} {part}: D = y + W e')
        else:
            e3 = [sp.expand(x.subs(W, 4 * n + wn).subs(n, 1 + pn)) for x in (cc_, d1, d2)]
            check(nn(e3[1] - absb(e3[2], (pn, wn)) - e3[0], (pn, wn)), f'S96 (ii): open start {rid_} {part}: e >= f for W >= 4 n_0')
# e >= 1 at an entry: W - (2 Pi - 1) >= 1 (||y'||_1 <= 2 Pi_{s+1} - 1 <= 2 Pi - 1); carriers on tiers s < j: W >= 3 n_s
PPs, Rs = sp.symbols('PPs Rs', nonnegative=True)
check(nn(6 * (1 + pS) * (2 + PP) - 2 - (2 * (2 + PP) - 1) - 1, (pS, PP)), 'S96: W >= 6 n Pi - 2 gives W - (2 Pi - 1) >= 1')
check(nn(6 * (1 + pS) * (2 + PPs) * (1 + Rs) - 2 - 3 * (1 + PPs), (pS, PPs, Rs)), 'S96: W >= 6 n Pi - 2 >= 3 n_s for s < j (Pi >= n_s + 1)')
# beta_j >= 3 n_j Pi M_j (S137-RULE), M_j >= 2 for j <= L - 2: W > beta_j - 2 >= 6 n_j Pi - 2
import random
import domains
rng = random.Random(97)
for _ in range(300):
    T = rng.randint(4, 8); ns = [rng.randint(1, 9) for _ in range(T)]; L_ = T - 1
    rl = domains.rule(ns)
    for j in range(L_ - 1):
        Pi, M_ = domains.pr(ns, 0, j - 1), domains.pr(ns, j + 1, L_ - 1)
        check(rl[j][0] >= 3 * ns[j] * Pi * M_ and M_ >= 2 and rl[j][0] - 2 >= 6 * ns[j] * Pi - 2, 'S96: beta_j >= 6 n_j Pi - 2 cross-check')
        if j >= 2:
            check(rl[j][0] >= ns[j] * M_ * (Pi * (ns[L_] + 1) + 1) and Pi >= 4, 'S97: beta_j >= n_j M (Pi (n_L + 1) + 1) cross-check')
led.append(dict(id='S96-SUPPORT', status='ANALYTIC_PROOF', what=f'S96 support: diagonal support m_t + 1 <= (n_t + 1)(m_{{t-1}} + 1) (28 letters, {nst} starts with ||y||_1 <= 2 n_0 + 1), K/P rows: {len(ENT)} entries, {len(CAR)} carriers keep e >= f, open starts e >= f (W >= 4 n_0)'))
# first letters at level 2: 23 closed two-variable first generators (row 001001), open three-variable middle generators (row 000000)
nfl = 0
for typ, rowst, gens, nc in (('first', '001001', GF, 2), ('mid', '000000', GM, 3)):
    for r in db['types'][typ]:
        if r['id'] not in gens or K.ncols(r) != nc:
            continue
        E = K.s53(r)
        row = [sp.expand(sp.sympify(E.get((rowst, x), 0)).subs(W, 2 * n - 1 + wn).subs(n, 1 + pn)) for x in K.L2]
        if all(e == 0 for e in row):
            continue
        check(nn(row[0] - absb(row[1], (pn, wn)), (pn, wn)) and nn(row[4] - absb(row[3], (pn, wn)), (pn, wn)), f'S96: first letter {r["id"]} has dominated leads for W >= 2n - 1')
        nfl += 1
check(nfl == 23 + 106, f'S96: 23 closed and 106 open first letters at level 2 ({nfl})')
led.append(dict(id='S96-FIRST', status='ANALYTIC_PROOF', what=f'S96: the {nfl} first letters at level 2 (23 closed, 106 open) have dominated leads for W >= 2n - 1'))
print(f'S96 support ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- S97
na = 0
for rid, E in rises:
    row = lambda st: [sp.expand(sp.sympify(E.get((st, y), 0))) for y in K.L2]
    rK1, rK2, rP1, rP2 = (row(x) for x in BL)
    for s in (1, -1):
        for psi, lab in (([sp.expand(x - s * y) for x, y in zip(rK1, rK2)], 'K'), ([sp.expand(x - s * y) for x, y in zip(rP2, rP1)], 'P')):
            KU, PU, KP = psi[0:3], psi[3:6], psi[6:9]
            main, zero = (KU, PU) if lab == 'K' else (PU, KU)
            check(all(x == 0 for x in zero), f'S97: psi of {rid} has no {"PU" if lab == "K" else "KU"} row')
            A = main[0] if lab == 'K' else main[1]
            oth = main[1] if lab == 'K' else main[0]
            check(sp.expand(oth + s * A) == 0, f'S97: leads A (1, -s) of {rid}')
            W3 = 3 * (1 + pS) + wS
            A3 = sp.expand(A.subs(W, W3).subs(SUB)); z3 = sp.expand(main[2].subs(W, W3).subs(SUB))
            check(nn(A3, (pS, wS)) and nn((2 * (1 + pS) + 1) * A3 - absb(z3, (pS, wS)), (pS, wS)), f'S97: A >= 0, |A z_0| <= (2n + 1) A for {rid}')
            k3 = [sp.expand(x.subs(W, W3).subs(SUB)) for x in KP]
            check(nn(k3[2] - absb(k3[0], (pS, wS)), (pS, wS)) and nn(k3[2] - absb(k3[1], (pS, wS)), (pS, wS)), f'S97: KP row kp >= |kt|, |pt| for {rid}')
            na += 1
# carrying psi through the level-2 letters (Lemma S93): the main row keeps A (1, -s) (mirror for P), z -> g z + c_0 with
# |g| <= n + 1, |g| + |c_0| <= 2n + 1 (so |z| <= (2 n_j + 2) M - 1); the other law row stays 0; the KP row is killed, or
# replaced by leads of modulus A and kp = A (W + z') (W - z' for P) (q >= 1 since W >= (2 n_j + 2) M), or kept by a carrier:
# leads +-(u_1, u_2), kp -> k' k + a.u with k' - |a_1| - |a_2| >= 1 for W >= 3n (so kp >= max|u_i| stays).
Az, zz, uu1, uu2, kk = sp.symbols('Az zz uu1 uu2 kk')
nprop = 0
KPT = {'kill': 0, 'entry': 0, 'carrier': 0}
for nm, (g, a, b, M1, M2, rid) in SL.items():
    for lab in ('K', 'P'):
        for s in (1, -1):
            main = [Az, -s * Az, Az * zz] if lab == 'K' else [-s * Az, Az, Az * zz]
            psi = sp.Matrix([(main + [0, 0, 0] if lab == 'K' else [0, 0, 0] + main) + [uu1, uu2, kk]])
            o = (psi * M2).applyfunc(sp.expand)
            mr, zr = (o[0:3], o[3:6]) if lab == 'K' else (o[3:6], o[0:3])
            check(all(x == 0 for x in zr), f'S97: {nm} keeps the other law row 0 ({lab})')
            check(sp.expand(mr[0] - main[0]) == 0 and sp.expand(mr[1] - main[1]) == 0, f'S97: {nm} keeps the leads ({lab})')
            zp = sp.expand(mr[2] / Az)
            check(all(sp.expand(zp.coeff(x)) == 0 for x in (uu1, uu2, kk)), f'S97: {nm}: z\' does not see the KP row')
            gg = sp.expand(zp.coeff(zz)); c0 = sp.expand(zp - gg * zz)
            gs, cs = (sp.expand(x.subs(n, 1 + pn)) for x in (gg, c0))
            check(nn(2 + pn - absb(gs, (pn,)), (pn,)) and nn(2 * (1 + pn) + 1 - absb(gs, (pn,)) - absb(cs, (pn,)), (pn,)), f'S97: {nm}: |g| <= n + 1, |g| + |c_0| <= 2n + 1 ({lab}, s = {s})')
            kp = o[6:9]
            if all(x == 0 for x in kp):
                KPT['kill'] += 1
            elif all(sp.expand(x).has(Az) for x in kp[:2]):
                check(all(sp.expand(x - Az) == 0 or sp.expand(x + Az) == 0 for x in kp[:2]) and (sp.expand(kp[2] - Az * (W + zp)) == 0 or sp.expand(kp[2] - Az * (W - zp)) == 0), f'S97: {nm}: KP entry (A-leads, kp = A (W +- z\'))')
                KPT['entry'] += 1
            else:
                L_ = [sp.expand(x) for x in kp[:2]]
                check(sorted(str(x.free_symbols) for x in L_) == sorted([str({uu1}), str({uu2})]), f'S97: {nm}: carrier leads +-(u_1, u_2)')
                check(all(sp.expand(x - x.coeff(uu1) * uu1 - x.coeff(uu2) * uu2) == 0 and abs(x.coeff(uu1)) + abs(x.coeff(uu2)) == 1 for x in L_), f'S97: {nm}: carrier leads are unit')
                k3 = sp.expand(kp[2])
                check(all(sp.expand(k3.coeff(x)) == 0 for x in (Az, zz)) and sp.expand(k3 - k3.coeff(kk) * kk - k3.coeff(uu1) * uu1 - k3.coeff(uu2) * uu2) == 0, f'S97: {nm}: carrier kp is linear in (k, u)')
                kc, a1_, a2_ = (sp.expand(k3.coeff(x).subs(W, 3 * n + wn).subs(n, 1 + pn)) for x in (kk, uu1, uu2))
                check(nn(kc - absb(a1_, (pn, wn)) - absb(a2_, (pn, wn)) - 1, (pn, wn)), f'S97: {nm}: carrier keeps kp >= max|u_i| for W >= 3n')
                KPT['carrier'] += 1
            nprop += 1
check(all(v_ > 0 for v_ in KPT.values()), f'S97: KP row cases {KPT}')
# z_0 = 0 when A = 0; m_0 = max(|z_0|, 1) <= 2 n_j + 1 (checked above), so |z| <= (2 n_j + 2) M - 1 at the cut after tier L - 1
led.append(dict(id='S97-CHAIN', status='ANALYTIC_PROOF', what=f'S97: psi carried through the level-2 letters ({nprop} letter x law x sign cases): leads kept, |g| <= n + 1, |g| + |c_0| <= 2n + 1, KP row {KPT}'))
# pairing with the 33 last generators into level 2
lastG = set(gc['types']['last']['generators'])
cols = K.last_cols(db, lastG)
check(len(cols) == 33, 'S97: 33 last generators into level 2')
cS = 1 + qS
Wp = (1 + pS) * (1 + mS) * (4 * cS + 5) - 2 + wS
Zb = (2 * (1 + pS) + 2) * (1 + mS) - 1
VP = (pS, qS, mS, wS)
npair = 0
for gid, col in cols:
    col = [sp.expand(sp.sympify(x).subs(n, cS).subs(W, Wp)) for x in col]
    for lead, oth, kp in ((col[0], col[1], col[2]), (col[4], col[3], col[5])):
        if lead == 0 and oth == 0 and kp == 0:
            continue
        check(nn(lead - absb(oth, VP) - absb(kp, VP) * Zb, VP), f'S97: pairing of {gid}')
        npair += 1
    if any(x != 0 for x in col[6:9]):
        check(nn(col[8] - absb(col[6], VP) - absb(col[7], VP), VP), f'S97: KP part of {gid}')
# W bounds used: beta_j >= n_j M (Pi (n_L + 1) + 1), Pi >= 4: >= n_j M (4 n_L + 5); n_j M (4 n_L + 5) - 2 >= (2 n_j + 2) M and >= 3 n_j
check(nn((1 + pS) * (1 + mS) * (4 * cS + 5) - 2 - ((2 * (1 + pS) + 2) * (1 + mS)), VP) and nn((1 + pS) * (1 + mS) * (4 * cS + 5) - 2 - 3 * (1 + pS), VP), 'S97: W >= (2 n_j + 2) M, W >= 3 n_j')
cc, dd, Pq = sp.symbols('cc dd Pq', nonnegative=True)
check(nn((1 + cc) * (cS + 2) + 2 * dd * (cS + 1) - ((1 + cc + dd) * (cS + 1) + 1), (cc, dd, qS)), 'S97: c (n_L + 2) + 2 d (n_L + 1) >= Pi (n_L + 1) + 1 (c >= 1, d >= 0, c + d = Pi)')
# the 42 last generators into level 1: dominated blocks for W >= 3 n_L
nl1 = 0
for r in db['types']['last']:
    if r['id'] in lastG and K.ncols(r) == 3:
        E = K.s53(r)
        g_ = {x: sp.expand(sp.sympify(E.get((x, '111111'), 0)).subs(W, 3 * n + wS).subs(n, 1 + pS)) for x in BL}
        check(nn(g_[BL[0]] - absb(g_[BL[1]], (pS, wS)), (pS, wS)) and nn(g_[BL[3]] - absb(g_[BL[2]], (pS, wS)), (pS, wS)), f'S97: block of {r["id"]} dominated')
        nl1 += 1
check(nl1 == 42, f'S97: 42 last generators into level 1 ({nl1})')
led.append(dict(id='S97-FR', status='ANALYTIC_PROOF', what=f'Proposition S97 (F_R): {na} functionals psi (144 rise generators x s x K/P), {npair} pairings with the 33 level-2 last generators, {nl1} level-1 last generators'))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_bounce.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
