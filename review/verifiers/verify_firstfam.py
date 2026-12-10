"""v2.28: the first family of the class rising at L - 1 (Theorem S88; T106, Theorems S71, S85, Propositions S86, S87),
independently of code/ (notes/FIRSTFAM.md).

    python3 review/verifiers/verify_firstfam.py

MAP      (T106) the products rise generator x last generator with the kinds of the first family (rise C0 + C1, last
         C0 + FC, and the mirror) give 240 distinct nonzero tails with 240 distinct U parts; 216 U parts are certified for
         (C1) (certificates/s88_cert.json.gz, S88-UPARTS) and their K and P rows are among the 1,178 rows of S88-KP, so those
         216 tails are nonnegative against every prefix (S84 argument); the other 24 are treated below. Written to
         review/out/t106_map.json (tail, generators, U, K and P parts, status).
CLASS    every letter acts on the K and P rows as a carrier (C0: both), an entry (C1: K, with P killed; FC: P, with K
         killed) or kills both (X, uT); the first letters are dead (f = 1, no K, P part), K- or P-alive, or have f = 0
         (u_K, u_P). So every prefix is K-alive, P-alive, dead, or f = 0, by its top non-carrier letter.
DOM      dead words: G_t(+-d) >= n_t (|d_1| + |d_2|) for mixed d (constant X letters, dead first points); the carriers of
         ratio -1 are at most the chain carrier on the same side, those of ratio n - 1 at most the X letter of ratio n with
         the same offset. Hence the chain bound of lib/vertex.py with stop letters X, uT and dead first points.
CERT     certificates/firstfam_cert.json.gz: for each of the 24 tails, the dead inequalities (lib/vertex.inequalities with
         the dead letters, every stop, both parities) and the K-alive and P-alive inequalities s_f - (piece bound of
         h_{L-2}) + E - |s_c| >= 0 (lib/firstfam.alive, S88-KTERM), checked exactly; f = 0 prefixes give Lambda k_1 >= 0 and
         Lambda q_2 >= 0 (S88-KP).
Writes review/out/ledger_firstfam.json and review/out/t106_map.json.
"""
import gzip, json, os, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import core_d as K
import uparts as U
import deadparts as D
import vertex as VX
import firstfam as FF

t00 = time.time()
led = []
n, W = K.n, K.W
db = K.load_db()
SL = K.singles(db)
T = VX.tables(SL, db)
DEAD, H0D = FF.dead_tables(SL, db, T)

# ---------------------------------------------------------------- CLASS
fv = sp.symbols('f y1 y2 c D1 D2 pp Q1 Q2')
kinds_l = {}
for nm, (g, a_, b_, M1, M2, rid) in SL.items():
    o = (sp.Matrix([list(fv)]) * M1).applyfunc(sp.expand)
    Kp, Pp = o[3:6], o[6:9]
    kz, pz = all(x == 0 for x in Kp), all(x == 0 for x in Pp)
    kcar = not kz and all(sp.expand(x).free_symbols <= set(fv[3:6]) | {n, W} for x in Kp)
    pcar = not pz and all(sp.expand(x).free_symbols <= set(fv[6:9]) | {n, W} for x in Pp)
    kent = not kz and sp.expand(Kp[0] - fv[0]) == 0
    pent = not pz and sp.expand(Pp[0] - fv[0]) == 0
    if nm.startswith('C0:'):
        check(kcar and pcar, f'CLASS: {nm} carries K and P')
    elif nm.startswith('C1:'):
        check(kent and pz, f'CLASS: {nm} enters K and kills P')
    elif nm.startswith('FC:'):
        check(pent and kz, f'CLASS: {nm} enters P and kills K')
    else:
        check((nm.startswith('X:') or nm.startswith('uT')) and kz and pz, f'CLASS: {nm} kills K and P')
nfd = nfa = nf0 = 0
for r in db['types']['first']:
    E = K.s53(r)
    v = [sp.expand(sp.sympify(E.get(('001001', c_), 0))) for c_ in K.L1]
    if all(x == 0 for x in v):
        continue
    if v[0] == 0:
        check(all(x == 0 for x in v[:4]) and (v[4:6] == [1, 0] and all(x == 0 for x in v[6:]) or v[8] == 1 and all(x == 0 for x in v[:8])), f'CLASS: {r["id"]} is u_K or u_P')
        nf0 += 1
    elif all(x == 0 for x in v[3:9]):
        nfd += 1
    else:
        check((v[3] == 1 and all(x == 0 for x in v[6:9]) and sp.expand(v[4] - W - v[1]) == 0 and sp.expand(v[5] - v[2]) == 0)
              or (v[6] == 1 and all(x == 0 for x in v[3:6]) and sp.expand(v[8] - W - v[2]) == 0 and sp.expand(v[7] - v[1]) == 0), f'CLASS: {r["id"]} enters K or P')
        nfa += 1
check(len(H0D) == nfd == 3, 'CLASS: three dead first points')
led.append(dict(id='FF-CLASS', status='ANALYTIC_PROOF', what=f'prefixes by the top non-carrier letter: C0 carry, C1/FC enter K/P, X/uT kill; first letters: {nfd} dead, {nfa} alive, {nf0} with f = 0'))

# ---------------------------------------------------------------- DOM
xq, zq, gq, hq, pq = sp.symbols('xq zq gq hq pq', nonnegative=True)
nq = 1 + pq
check({(0, -n, n), (0, n, -n)} <= set(DEAD) and {(0, -n, n), (0, n, -n)} <= set(H0D), 'DOM: the constant X letters and the dead first points (n (|d_1| + |d_2|))')
coef_ok = lambda e: sp.expand(e) == 0 or all(c_ >= 0 for c_ in sp.Poly(sp.expand(e), xq, zq, gq, hq, pq).coeffs())
for d in ((xq, -zq), (-xq, zq)):
    G1 = xq + zq + gq                                    # G_{t-1}(+-d) >= n_{t-1} (|d_1| + |d_2|) >= |d_1| + |d_2|
    off = lambda a_, b_: sp.expand(a_.subs(n, nq) * d[0] + b_.subs(n, nq) * d[1])
    for nm, (g, a_, b_, M1, M2, rid) in SL.items():
        if not nm.startswith('C0:'):
            continue
        if sp.expand(g + 1) == 0:                         # ratio -1 on G(-d) vs a chain carrier (ratio -(n + 1)) on G(-d)
            check(any(coef_ok((nq + 1) * G1 + off(a2, b2) - (G1 + off(a_, b_))) for g2, a2, b2 in T[0]), f'DOM: ratio -1 carrier {nm} <= chain carrier')
        elif sp.expand(g - n + 1) == 0:                   # ratio n - 1 on G(d) vs X letter (ratio n, same offset) on h(d) >= G(d) >= 0
            check((n, a_, b_) in DEAD, f'DOM: X letter of ratio n with the offset of {nm}')
            check(coef_ok(nq * (G1 + hq) + off(a_, b_) - ((nq - 1) * G1 + off(a_, b_))), f'DOM: ratio n - 1 carrier {nm} <= X letter')
led.append(dict(id='FF-DOM', status='ANALYTIC_PROOF', what='dead words: carriers of ratio -1 and n - 1 dominated (G >= n (|d_1| + |d_2|), G <= h); stop letters X, uT'))
# Q_0 and Q_{L-2} (lib/vertex.qforms): delta_k of the rule forms, on explicit paths
import random, math
import domains
rng = random.Random(2808)
for _ in range(300):
    ns = [rng.randint(1, 7) for _ in range(rng.randint(7, 12))]
    L_ = len(ns) - 1
    prr = lambda i, j: math.prod(ns[k] + 1 for k in range(i, j + 1))
    rl = domains.rule(ns)
    Pi_, a_, b_ = prr(1, L_ - 3), ns[L_ - 2], ns[L_ - 1]
    check(rl[0][1] == (2 * ns[0] + 1) * Pi_ * (a_ + 1) * (b_ + 1) - 1 and rl[L_ - 2][1] == (2 * a_ * (ns[0] + 1) * Pi_ + 1) * (b_ + 1) - 1, 'QFORMS: delta_0, delta_{L-2}')
led.append(dict(id='FF-QFORMS', status='ANALYTIC_PROOF', what='Q_0, Q_{L-2} (Theorem 25 forms, valid for W >= W*): delta_0 = (2 n_0 + 1) Pi (a + 1)(b + 1) - 1, delta_{L-2} = (2 a Pi\' + 1)(b + 1) - 1 (rule forms; 300 explicit paths), beta_0, beta_{L-2} of U-REGION'))
print(f'CLASS, DOM ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- MAP (T106)
cs88 = json.load(gzip.open(os.path.join(R_, 'certificates', 's88_cert.json.gz'), 'rt'))
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
Rs = dict(K.rises(db, set(gc['types']['mid']['generators'])))
Cl = dict(K.last_cols(db, set(gc['types']['last']['generators'])))
kinds = {r['id']: sorted({'+'.join(sorted(k for k, cnt in vl if cnt)) for vl, ch in r['provenance']}) for t in ('mid', 'last') for r in db['types'][t]}
first = {(('C0+C1',), ('C0+FC',)), (('C0+FC',), ('C0+C1',))}
tails = {}
nprod = 0
for ci, cvv in Cl.items():
    colv = sp.Matrix([sp.expand(e.subs(n, U.c)) for e in cvv])
    for rr, M in Rs.items():
        t = tuple((M.subs(n, U.b) * colv).applyfunc(sp.expand))
        if all(e == 0 for e in t) or (tuple(kinds[rr]), tuple(kinds[ci])) not in first:
            continue
        nprod += 1
        tails.setdefault('|'.join(map(str, t)), []).append([rr, ci])
rows = []
for key, gens in sorted(tails.items()):
    t = key.split('|')
    uk, kk, pk = '|'.join(t[0:3]), '|'.join(t[3:6]), '|'.join([t[6], t[8], t[7]])
    mode = cs88['u'][uk]['mode'] if uk in cs88['u'] else 'zero'
    for row in (kk, pk):
        check(row == '0|0|0' or row in cs88['kp'], 'MAP: K/P row among the rows of S88-KP')
    rows.append(dict(tail=key, generators=gens, U=uk, K=kk, P=pk, status='direct: (C1) certified U part + S88-KP rows' if mode != 'open' else 'compensated (FF-CERT)'))
check(len(rows) == 240 and len({r['U'] for r in rows}) == 240, 'MAP: 240 first-family tails, 240 distinct U parts')
openT = [r for r in rows if r['status'].startswith('compensated')]
check(len(openT) == 24, 'MAP: 24 with an open U part')
json.dump(dict(products=nprod, tails=rows), open(os.path.join(R_, 'out', 't106_map.json'), 'w'), indent=0)
led.append(dict(id='FF-MAP', status='ANALYTIC_PROOF', what=f'T106: {nprod} products of first-family kinds, 240 distinct tails: 216 direct (U part certified, K/P rows of S88-KP), 24 compensated'))
print(f'MAP ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- CERT
fc_ = json.load(gzip.open(os.path.join(R_, 'certificates', 'firstfam_cert.json.gz'), 'rt'))
check(set(fc_) == {r['tail'] for r in openT}, 'CERT: the file covers exactly the 24 tails')
loc = {'a': U.a, 'b': U.b, 'c': U.c, 'W': W}
P_ = lambda s: tuple(sp.sympify(x, locals=loc) for x in s.split('|'))
subs_u, subs_d = U.subdomains(), D.subdomains2()
nin = 0
for r in openT:
    rec = fc_[r['tail']]
    plan = [(subs_u[0], subs_d[0])] if rec['domain'] == 'base' else list(zip(subs_u[1:], subs_d[1:]))
    check(rec['certs'] is not None and set(rec['certs']) == {p[0][0] for p in plan}, 'CERT: domains')
    u = P_(r['U'])
    for (nm, *su), (nm2, *sd) in plan:
        cc = rec['certs'][nm]
        items = list(VX.inequalities(T, u, su, sd, letters=DEAD, h0=H0D, dom=False, qx=True))
        check(len(items) == len(cc['dead']), 'CERT: number of dead inequalities')
        for (k_, kind, polys, G, pcs, reg), (ks, cert) in zip(items, cc['dead']):
            gfn = U.generators if reg == 'U' else D.generators2
            check(list(map(str, k_)) == ks and VX.check_cert(polys[0], G, gfn, pcs, cert, reg), f'CERT: dead {ks}')
            nin += 1
        for part in ('K', 'P'):
            items = list(FF.alive(u, P_(r[part]), su))
            check(len(items) == len(cc[part]), 'CERT: number of alive inequalities')
            for (k_, F, G, pc), (ks, cert) in zip(items, cc[part]):
                check(list(map(str, k_)) == ks and VX.check_cert(F, G, U.generators, pc, cert, 'U'), f'CERT: {part}-alive {ks}')
                nin += 1
led.append(dict(id='FF-CERT', status='ANALYTIC_PROOF', what=f'the 24 first-family tails with an open U part: {nin} dead and alive inequalities certified exactly (every stop, both parities)'))
json.dump(led, open(os.path.join(R_, 'out', 'ledger_firstfam.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
