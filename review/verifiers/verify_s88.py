"""v2.23: the class rising at L - 1 (Theorem S88), cut L - 2, independently of code/ (notes/S88.md).

    python3 review/verifiers/verify_s88.py

KTERM    the K term of a prefix entering K on a tier <= L - 2 is >= E - |s_c| when k_1 >= 0 and E >= 0, E = k_1 (W - m - 1)
         - |k_2| (m + 1), m = 2 Pi_{L-2} - 2 (BOX-UBOUND; carrier action of the C0 block, g <= n - 1, |v| <= n; W >= 2 Pi_{L-2} - 3
         on the region); the P term likewise with the mirrored row (p, q_2, q_1); the letters u_K, u_P give Lambda k_1, Lambda q_2.
LEVEL2   X_{L-2} = (a + 1) X' + a [T even], Z_{L-2} = (a + 1) Z' + a [T odd], Pi_{L-2} = (a + 1) Pi' (recursion of X, Z at the tier
         L - 2 = T + 1); the larger side of the pair at L - 2 is the positive one for odd T (PREM-SIDED, U-PIECES).
T4       for T >= 4: S0 >= 10 and S1 >= 5 (all letters 1 at T = 4 is the minimum; both sums at least double from T to T + 1).
KP       (P105) every nonzero K row and mirrored P row of the class (1,178): k_1 >= 0, E >= 0, E - |s_c| >= 0, both parities
         (certificates/s88_cert.json.gz, checked exactly).
UCERT    (C1) for 1,660 of the 1,716 distinct U parts (8 pieces of h_{L-2}; modes base, split, base4 = with T >= 4).
UOPEN    the other 56: 24 of the first family (rise C0 + C1 with last C0 + FC, and the mirror) with exact witnesses F < 0 on paths
         with T >= 4 and W above every Theorem 25 root (the extra last form for even T included): they need the compensation of
         Theorems S71, S85, S86, S87; 32 of the second family (last FC + X, mirror C1 + X) and of the kinds C0 + C1 / C1 + FC (and
         mirrors): open here (P103_verify remains partial).
COVERAGE (last) all products rise generator (n = b) x last generator (n = c): the U parts and K/P rows are exactly those of the file.
Writes review/out/ledger_s88.json.
"""
import gzip, json, math, os, random, sys, time
from fractions import Fraction as Fr
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import core_d as K
import domains
import h1
import uparts as U
import deadparts as D

t00 = time.time()
led = []
n, W = K.n, K.W
a, b, c = U.a, U.b, U.c
db = K.load_db()
SL = K.singles(db)
cert = json.load(gzip.open(os.path.join(R_, 'certificates', 's88_cert.json.gz'), 'rt'))
uN = sp.Symbol('uN', nonnegative=True)


def nn(e, vars_):
    e = sp.expand(e)
    return e == 0 or all(x >= 0 for x in sp.Poly(e, *vars_).coeffs())


# ---------------------------------------------------------------- KTERM
sk1, sk2, sc_ = sp.symbols('sk1 sk2 sc_')
nC0 = 0
for nm, (g, a_, b_, M1, M2, rid) in SL.items():
    if nm[:2] != 'C0':
        continue
    nC0 += 1
    KK = M1[3:6, 3:6]
    check(KK == M1[6:9, 6:9], f'KTERM: P block = K block for {nm}')
    img = (KK * sp.Matrix([sc_, sk1, sk2])).applyfunc(sp.expand)
    check(sp.expand(img[0] + sc_ + a_ * sk1 + b_ * sk2) == 0 and sp.expand(img[1] - (W - g) * sk1) == 0 and sp.expand(img[2] - (W - g) * sk2) == 0,
          f'KTERM: tail action for {nm}')
    gg, aa, bb = (sp.expand(x.subs(n, 1 + uN)) for x in (g, a_, b_))
    check(nn(uN - gg, (uN,)) and nn(1 + uN - aa, (uN,)) and nn(1 + uN + aa, (uN,)) and nn(1 + uN - bb, (uN,)) and nn(1 + uN + bb, (uN,)),
          f'KTERM: g <= n - 1, |a|, |b| <= n for {nm}')
check(nC0 == 9, 'KTERM: nine C0 letters')
for todd in (0, 1):
    f = U.forms(1 + U.A, 1 + U.B, 1 + U.C, todd)
    P2 = (1 + U.A + 1) * f['Pp']
    check(U.nonneg(f['fW'] - 2 * P2 + 3), f'KTERM: W >= 2 Pi_(L-2) - 3 on the region (parity {todd})')
    check(D.alive_E(U.A, U.B, f['fW'], P2) == U.A * (f['fW'] - (2 * P2 - 2) - 1) - U.B * ((2 * P2 - 2) + 1), 'KTERM: E statement')
led.append(dict(id='S88-KTERM', status='ANALYTIC_PROOF', what='K/P term of a prefix entering K (P) on a tier <= L - 2: >= E - |s_c| for k_1 >= 0, E >= 0, m = 2 Pi_(L-2) - 2'))
print(f'KTERM ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- LEVEL2, T4
T4_S0, T4_S1 = 10, 5                       # lower bounds of S0, S1 for T >= 4 (proved below)


def lvl2(f, fa, todd):
    """X, Z, Pi at the tier L - 2 and the parity of that tier (for the sides of PREM-SIDED)"""
    return (fa + 1) * f['Xp'] + (0 if todd else fa), (fa + 1) * f['Zp'] + (fa if todd else 0), (fa + 1) * f['Pp'], 1 - todd


for todd in (0, 1):            # tier L - 2 = T + 1 is odd iff T is even: X_t = (n + 1) X_{t-1} + n [t odd], Z_t = (n + 1) Z_{t-1} + n [t even]
    f = U.forms(1 + U.A, 1 + U.B, 1 + U.C, todd)
    av = 1 + U.A
    tier_odd = todd == 0
    want = ((av + 1) * f['Xp'] + (av if tier_odd else 0), (av + 1) * f['Zp'] + (0 if tier_odd else av), (av + 1) * f['Pp'], 1 if tier_odd else 0)
    check(lvl2(f, av, todd) == want, f'LEVEL2: X, Z, Pi and the parity at the tier L - 2 (T parity {todd})')
    check(want[0] + want[1] + 1 == 2 * want[2], 'LEVEL2: X + Z + 1 = 2 Pi at L - 2')
ns4 = sp.symbols('m1:5', nonnegative=True)       # n_j = 1 + m_j, tiers 1..4
nv = [1 + x for x in ns4]
pr4 = lambda i, j: sp.Mul(*[nv[k - 1] + 1 for k in range(i, j + 1)])
S0_4 = sum(nv[j - 1] * pr4(j + 1, 4) for j in (1, 3))
S1_4 = sum(nv[j - 1] * pr4(j + 1, 4) for j in (2, 4))
check(nn(S0_4 - T4_S0, ns4) and nn(S1_4 - T4_S1, ns4), 'T4: S0 >= 10, S1 >= 5 at T = 4')
# from T to T + 1: S0' = (n + 1) S0 + n [T + 1 odd] >= S0, S1' = (n + 1) S1 + n [T + 1 even] >= S1
led.append(dict(id='S88-LEVEL2', status='ANALYTIC_PROOF', what='X, Z, Pi at the tier L - 2 from the region at L - 3; S0 >= 10, S1 >= 5 for T >= 4'))
print(f'LEVEL2 ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- certificates
syms = {'a': a, 'b': b, 'c': c, 'W': W}


def parse(key):
    return tuple(sp.sympify(x, locals=syms) for x in key.split('|'))


def chk(F, gens, mult):
    return isinstance(mult, list) and all(0 <= k < len(gens) for k, _, _ in mult) and U.check_mult(F, gens, [tuple(x) for x in mult])


def kp_ok(row, cv):
    if cv.get('mode') != 'base':
        return False
    for todd in (0, 1):
        f = U.forms(1 + U.A, 1 + U.B, 1 + U.C, todd)
        sc, k1, k2 = (U.tofl(x, 1 + U.A, 1 + U.B, 1 + U.C, f['fW']) for x in row)
        if not U.nonneg(k1):
            return False
        E = D.alive_E(k1, U.absp(k2), f['fW'], lvl2(f, 1 + U.A, todd)[2])
        if not (chk(E, U.generators(f['G'], []), cv['cert'][todd][0]) and chk(E - U.absp(sc), U.generators(f['G'], []), cv['cert'][todd][1])):
            return False
    return True


def u_ok(u, cv):
    mode = cv.get('mode')
    doms = U.subdomains()
    if mode in ('base', 'base4'):
        plan = [(doms[0], cv['cert'])]
    elif mode in ('split', 'split4') and len(cv['cert']) == 27:
        plan = list(zip(doms[1:], cv['cert']))
    else:
        return False
    t4 = mode.endswith('4')
    for (nm, fa, fb, fc), cc in plan:
        for todd in (0, 1):
            f = U.forms(fa, fb, fc, todd)
            G = f['G'] + ([U.S0 - T4_S0, U.S1 - T4_S1] if t4 else [])
            sf, s1, s2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in u)
            X2, Z2, P2, par2 = lvl2(f, fa, todd)
            pcs = U.pieces(-s1, -s2, X2, Z2, P2, par2)
            if len(cc[todd]) != len(pcs):
                return False
            for (pn, bnd, pc), mult in zip(pcs, cc[todd]):
                if not chk(sf - bnd, U.generators(G, pc), mult):
                    return False
    return True


for key in sorted(cert['kp']):
    check(kp_ok(parse(key), cert['kp'][key]), f'KP: row {key[:40]}')
led.append(dict(id='S88-KP', status='ANALYTIC_PROOF', what=f'the {len(cert["kp"])} K/P rows of the class: k_1 >= 0, E >= 0, E - |s_c| >= 0 (S88-KTERM), both parities'))
print(f'KP {len(cert["kp"])} ({time.time() - t00:.0f}s)', flush=True)
openU = []
stat = {}
for key in sorted(cert['u']):
    cv = cert['u'][key]
    stat[cv['mode']] = stat.get(cv['mode'], 0) + 1
    if cv['mode'] == 'open':
        openU.append(key)
        continue
    check(u_ok(parse(key), cv), f'UCERT: U part {key[:40]}')
led.append(dict(id='S88-UCERT', status='ANALYTIC_PROOF', what=f'(C1) at the cut L - 2 for {len(cert["u"]) - len(openU)} of {len(cert["u"])} U parts ({stat})'))
print(f'UCERT {stat} ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- COVERAGE (products) and UOPEN classification
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
Rs = dict(K.rises(db, set(gc['types']['mid']['generators'])))
Cl = dict(K.last_cols(db, set(gc['types']['last']['generators'])))
kinds = {r['id']: sorted({'+'.join(sorted(k for k, cnt in vl if cnt)) for vl, ch in r['provenance']}) for t in ('mid', 'last') for r in db['types'][t]}
Uk, KPk, src = set(), set(), {}
nprod = 0
for ci, cvv in Cl.items():
    colv = sp.Matrix([sp.expand(e.subs(n, c)) for e in cvv])
    for rr, M in Rs.items():
        t = tuple((M.subs(n, b) * colv).applyfunc(sp.expand))
        if all(e == 0 for e in t):
            continue
        nprod += 1
        if any(e != 0 for e in t[0:3]):
            k_ = '|'.join(str(e) for e in t[0:3])
            Uk.add(k_)
            src.setdefault(k_, set()).add((tuple(kinds[rr]), tuple(kinds[ci])))
        for row in (t[3:6], (t[6], t[8], t[7])):
            if any(e != 0 for e in row):
                KPk.add('|'.join(str(e) for e in row))
check(Uk == set(cert['u']) and KPk == set(cert['kp']), f'COVERAGE: U parts {len(Uk)} and K/P rows {len(KPk)} = the certificate file')
first = {(('C0+C1',), ('C0+FC',)), (('C0+FC',), ('C0+C1',))}
nfirst = sum(1 for k in openU if src[k] <= first)
check(all(len(src[k]) == 1 for k in openU), 'UOPEN: one kind pair for every open U part')
# witnesses for the first-family open U parts: exact F < 0 at T >= 4, W above every Theorem 25 root (extra form included)
H0 = []
for r in db['types']['first']:
    E = K.s53(r)
    v = [sp.expand(E.get(('001001', c_), 0)) for c_ in K.L1]
    if v[0] == 1:
        H0.append((sp.lambdify(n, v[1]), sp.lambdify(n, v[2])))


def h_exact(ns, d):
    p = max(Fr(y1(ns[0])) * d[0] + Fr(y2(ns[0])) * d[1] for y1, y2 in H0)
    q = max(-(Fr(y1(ns[0])) * d[0] + Fr(y2(ns[0])) * d[1]) for y1, y2 in H0)
    for nn_ in ns[1:]:
        mp = max((nn_ + (1 if d[j] > 0 else 0)) * d[j] for j in (0, 1))
        mq = max((nn_ + (1 if -d[j] > 0 else 0)) * (-d[j]) for j in (0, 1))
        p, q = max(nn_ * p + mp, (nn_ + 1) * q - nn_ * min(d)), max(nn_ * q + mq, (nn_ + 1) * p + nn_ * max(d))
    return p


def above_roots(ns):
    lf = h1.Path([('t', x - 1) for x in ns]).forms()
    fms = list(domains.rule(ns)) + [(int(lf[k][0]), int(lf[k][1])) for k in ('L', 'L+1') if k in lf]
    r = max((B_ + math.sqrt(B_ * B_ + 4 * (B_ - D_))) / 2 for B_, D_ in fms)
    z = Fr(math.ceil(r * 10 ** 6), 10 ** 6)
    check(all(z * z - B_ * z - (B_ - D_) >= 0 and 2 * z >= B_ for B_, D_ in fms), 'UOPEN: z above the largest roots')
    return z


nwit = 0
for k in openU:
    if not src[k] <= first:
        continue
    u = parse(k)
    rnd = random.Random(5)
    found = False
    for _ in range(300):
        L = rnd.randint(7, 10)
        ns = [rnd.choice([1, 1, 2, 3]) for _ in range(L - 1)] + [rnd.choice([1, 1, 2, 3, 4]) for _ in range(2)]
        z = above_roots(ns)
        Wr = sp.Rational((z - 1).numerator, (z - 1).denominator)
        sf_, s1_, s2_ = (Fr(str(sp.expand(x.subs({b: ns[L - 1], c: ns[L], W: Wr})))) for x in u)
        if sf_ - h_exact(ns[:L - 1], (-s1_, -s2_)) < 0:
            found = True
            break
    check(found, f'UOPEN: witness for the first-family U part {k[:40]}')
    nwit += 1
others = sorted({src[k].__iter__().__next__() for k in openU if not src[k] <= first})
led.append(dict(id='S88-UOPEN', status='ANALYTIC_PROOF', what=f'{len(openU)} U parts without certificate: {nfirst} of the first family, each with an exact witness '
                f'F < 0 at T >= 4 (compensation needed: Theorems S71, S85, S86, S87), and {len(openU) - nfirst} of the kinds {others} (open here)'))
led.append(dict(id='S88-COVERAGE', status='ANALYTIC_PROOF', what=f'{nprod} nonzero products: {len(Uk)} U parts, {len(KPk)} K/P rows (all K/P rows certified)'))
print(f'UOPEN {len(openU)} ({nfirst} first family, {nwit} witnesses), COVERAGE {nprod} products ({time.time() - t00:.0f}s)', flush=True)
check(len(KPk) == 1178 and len(openU) == 56 and nfirst == 24 and nwit == 24, 'counts')
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_s88.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
