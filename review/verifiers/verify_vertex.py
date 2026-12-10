"""v2.28: (C1) for the 32 vertex-type U parts of the class rising at L - 1 (Theorem S88; Propositions S80, S81; P103_verify),
independently of code/ (notes/VERTEX.md).

    python3 review/verifiers/verify_vertex.py

TABLE    the single-variable letters of the database act on the U ratio by y -> g y + v; the chain carriers (ratio -(n + 1))
         are exactly C0:10/01, C0:10/00 (v = (-n, 0), (0, -n)); the first letters give the nine points of H_0.
CHAIN    h_t(d) = max over the letters of tier t of d.v + |g| h_{t-1}(sign(g) d) (Lemma S64). Take the top letter that is
         not a chain carrier, on tier tau: h_{L-2}(d) <= max_tau C_tau, C_tau the stop value (that letter on h_{tau-1},
         PREM-SIDED) carried up the chain. Pruning drops a letter only if another of the same ratio has offsets at least as
         large for the sign pattern (checked for every n >= 1). At tau = L - 2 an option on the smaller side with ratio
         |g| <= n may instead be compared with the chain carrier: (n + 1 - |g|) Lc >= d.v - d.v_flip, where Lc <= the
         smaller side (the constant letters C1:01/00, FC:00/01 of tier L - 3 give (n + 1) M + n m >= 2 M + m), and the
         larger side is >= the smaller (PREM-SIDED); such words are covered by the stops tau < L - 2.
SLICES   tau = 1 at even T >= 4: E_even(2..T) >= 5, E_odd(2..T) >= 2; tau odd >= 3 at even T: R0 >= 2, R1 >= 1,
         E_even(tau + 1..T) >= 1 (minimal paths and the concatenation rule). The extra last form 'L+1' of even T in the
         slice tau = 1 equals lib/h1 (concatenation of the parity sums, symbolically).
CERT     certificates/vertex_cert.json.gz: every inequality of lib/vertex.inequalities for the 32 parts (base domain or the
         27 subdomains), checked exactly (multipliers of the constraints of Theorem 25 including Q_tau, z >= beta_tau and,
         at even T, the extra last form).
COVERAGE the 32 parts are the open U parts of certificates/s88_cert.json.gz whose generation kinds are not those of the
         first family (products recomputed from the database).
CROSS    exact h_{L-2} on explicit paths (all letters, H_0) at W = W* (Theorem 25 roots incl. the extra form): (C1) holds
         (not counted as proof).
Writes review/out/ledger_vertex.json.
"""
import gzip, json, os, random, sys, time
from fractions import Fraction as Fr
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import core_d as K
import uparts as U
import deadparts as D
import vertex as VX
import h1
import domains

t00 = time.time()
led = []
n, W = K.n, K.W
db = K.load_db()
SL = K.singles(db)
T = VX.tables(SL, db)
CHAIN, OTHER, H0 = T

# ---------------------------------------------------------------- TABLE
for nm, (g, a_, b_, M1, M2, rid) in SL.items():
    f_, y1, y2 = sp.symbols('f_ y1_ y2_')
    Uv = (sp.Matrix([[f_, y1, y2]]) * M1.extract([0, 1, 2], [0, 1, 2])).applyfunc(sp.expand)
    check(sp.expand(Uv[0] - f_) == 0 and sp.expand(Uv[1] - g * y1 - a_ * f_) == 0 and sp.expand(Uv[2] - g * y2 - b_ * f_) == 0, f'TABLE: U map of {nm}')
check(set(CHAIN) == {(-n - 1, -n, 0), (-n - 1, 0, -n)}, 'TABLE: the chain carriers')
check(len(H0) == 9, 'TABLE: nine points of H_0')
check((0, n + 1, -n) in OTHER and (0, -n, n + 1) in OTHER, 'TABLE: the constant letters C1:01/00, FC:00/01')
led.append(dict(id='VX-TABLE', status='ANALYTIC_PROOF', what=f'{len(CHAIN)} chain carriers, {len(OTHER)} other letter actions, 9 points of H_0 (database)'))

# ---------------------------------------------------------------- CHAIN (pruning, Lc, larger >= smaller)
for s1, s2 in ((1, -1), (-1, 1), (1, 1), (-1, -1)):
    kept = VX.prune(OTHER, s1, s2)
    for g, a_, b_ in OTHER:
        if (g, a_, b_) in kept:
            continue
        check(any(sp.expand(g2 - g) == 0 and VX.ge(s1 * a2, s1 * a_) and VX.ge(s2 * b2, s2 * b_) for g2, a2, b2 in kept), 'CHAIN: pruned letter dominated')
    if s1 * s2 < 0:
        check(VX.chain_value(CHAIN, s1, s2) is not None, 'CHAIN: one chain carrier dominates')
Mq, mq, Xq, Zq, pq = sp.symbols('Mq mq Xq Zq pq', nonnegative=True)
check(sp.expand((2 + pq) * Mq + (1 + pq) * mq - (2 * Mq + mq) - pq * (Mq + mq)) == 0, 'CHAIN: (n + 1) M + n m >= 2 M + m')
check(sp.expand(VX.sided(Mq + mq, mq, Xq, Zq, True) - VX.sided(Mq + mq, mq, Xq, Zq, False)) == Mq, 'CHAIN: larger side - smaller side bound = M - m >= 0')
led.append(dict(id='VX-CHAIN', status='ANALYTIC_PROOF', what='chain decomposition of h_{L-2} by the top non-chain letter; pruning, the flip comparison at tau = L - 2 (Lc), PREM-SIDED'))

# ---------------------------------------------------------------- SLICES
m = sp.symbols('m2:9', nonnegative=True)
nn_ = lambda e, vs: sp.expand(e) == 0 or all(x >= 0 for x in sp.Poly(sp.expand(e), *vs).coeffs())
nv = {j: 1 + m[j - 2] for j in range(2, 9)}
pr = lambda i, j: sp.Mul(*[nv[k] + 1 for k in range(i, j + 1)])
Eseg = lambda p, i, j: sum(nv[k] * pr(k + 1, j) for k in range(i, j + 1) if k % 2 == p)
check(nn_(Eseg(0, 2, 4) - 5, m) and nn_(Eseg(1, 2, 4) - 2, m), 'SLICES: tau = 1, T = 4: E_even >= 5, E_odd >= 2')
for p in (0, 1):
    check(nn_(Eseg(p, 2, 6) - Eseg(p, 2, 4), m), 'SLICES: T -> T + 2 does not decrease the parity sums')
check(nn_(Eseg(1, 2, 2) + nv[2] * 0, m), 'SLICES')
# tau odd >= 3: prefix tiers 1..tau-1 (relabelled 2..3 here: odd j = 1 -> index 2): R0 = n_1 (n_2 + 1) >= 2, R1 = n_2 >= 1
check(nn_(nv[2] * (nv[3] + 1) - 2, m) and nn_(nv[3] - 1, m), 'SLICES: tau = 3: R0 >= 2, R1 >= 1')
check(nn_(Eseg(0, 4, 4) - 1, m), 'SLICES: E_even(tau + 1..T) >= 1 (contains j = T)')
# the extra form 'L+1' of lib/h1 in the slice tau = 1 (T even, L = T + 3 tiers 0..L; tiers T+1, T+2, T+3 = a, b, c)
n0s, nus, Ls, E1s, E2s, as_, bs, cs = sp.symbols('n0s nus Ls E1s E2s as_ bs cs', positive=True)
pr2L, pr2L1, pr2L2 = Ls * (as_ + 1) * (bs + 1) * (cs + 1), Ls * (as_ + 1) * (bs + 1), Ls * (as_ + 1)
E0_2L1 = E1s * (as_ + 1) * (bs + 1) + bs               # even j in 2..L-1: block, tier T+1 (odd), tier T+2 = L-1 (even)
E1_3L1 = E2s * (as_ + 1) * (bs + 1) + as_ * (bs + 1)   # odd j in 3..L-1
E1_3L2 = E2s * (as_ + 1) + as_
e2 = nus * pr2L1 + E0_2L1
beta_h1 = n0s * nus * pr2L + cs * (2 * e2 + 1) + E1_3L1 * (cs + 1)
delta_h1 = (bs + 1) * (n0s * nus * pr2L2 + E1_3L2)
g1 = D.tau_forms(1 + D.A2, 1 + D.B2, 1 + D.C2, 0, 1)
bx, dx = VX.extra_even(g1, 1 + D.A2, 1 + D.B2, 1 + D.C2)
toS = lambda p: sp.sympify(str(p).replace('^', '**'), locals={'A': as_ - 1, 'B': bs - 1, 'C': cs - 1, 'N0': n0s - 1, 'V': nus - 1, 'E1': E1s, 'E2': E2s, 'R0': 0, 'R1': 0, 'w': 0})
LamS = 1 + E1s + E2s
check(sp.expand(toS(bx) - beta_h1.subs(Ls, LamS)) == 0 and sp.expand(toS(dx) - delta_h1.subs(Ls, LamS)) == 0, "SLICES: extra form 'L+1' = lib/h1 (Lambda = 1 + E_even + E_odd)")
# numeric cross-check of the slice quantities on explicit paths against lib/h1
rng = random.Random(28)
for _ in range(60):
    T_ = rng.choice([4, 6, 8, 10])
    ns = [rng.randint(1, 5) for _ in range(T_ + 4)]           # tiers 0..L, L = T + 3
    segs = [('t', x - 1) for x in ns]
    P_ = h1.Path(segs)
    bL1, dL1 = P_.forms()['L+1']
    prr = lambda i, j: sp.Mul(*[ns[k] + 1 for k in range(i, j + 1)])
    Ev = sum(ns[k] * prr(k + 1, T_) for k in range(2, T_ + 1) if k % 2 == 0)
    Eo = sum(ns[k] * prr(k + 1, T_) for k in range(2, T_ + 1) if k % 2 == 1)
    sub = {n0s: ns[0], nus: ns[1], Ls: prr(2, T_), E1s: Ev, E2s: Eo, as_: ns[T_ + 1], bs: ns[T_ + 2], cs: ns[T_ + 3]}
    check(beta_h1.subs(sub) == bL1 and delta_h1.subs(sub) == dL1 and prr(2, T_) == 1 + Ev + Eo, 'SLICES: cross-check with lib/h1')
led.append(dict(id='VX-SLICES', status='ANALYTIC_PROOF', what="slices tau = 1 and tau >= 3 at even T; the extra last form 'L+1' in the slice tau = 1 equals lib/h1 (symbolic; 60 explicit paths)"))
print(f'TABLE, CHAIN, SLICES ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- COVERAGE
cs88 = json.load(gzip.open(os.path.join(R_, 'certificates', 's88_cert.json.gz'), 'rt'))
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
Rs = dict(K.rises(db, set(gc['types']['mid']['generators'])))
Cl = dict(K.last_cols(db, set(gc['types']['last']['generators'])))
kinds = {r['id']: sorted({'+'.join(sorted(k for k, cnt in vl if cnt)) for vl, ch in r['provenance']}) for t in ('mid', 'last') for r in db['types'][t]}
first = {(('C0+C1',), ('C0+FC',)), (('C0+FC',), ('C0+C1',))}
src = {}
for ci, cvv in Cl.items():
    colv = sp.Matrix([sp.expand(e.subs(n, U.c)) for e in cvv])
    for rr, M in Rs.items():
        t = tuple((M.subs(n, U.b) * colv).applyfunc(sp.expand))
        if any(e != 0 for e in t[0:3]):
            src.setdefault('|'.join(str(e) for e in t[0:3]), set()).add((tuple(kinds[rr]), tuple(kinds[ci])))
check(set(src) == set(cs88['u']), 'COVERAGE: U parts = s88_cert')
openU = sorted(k for k, v in cs88['u'].items() if v['mode'] == 'open')
vert = [k for k in openU if not src[k] <= first]
check(len(openU) == 56 and len(vert) == 32, f'COVERAGE: 56 open U parts, 32 not of the first family ({len(vert)})')
# the hull vertices of Table S4 that are U parts of the class (V1, V4, V5, V7, V8, V9, V10 and mirrors): certified for (C1)
Wz = W + 1
TS4 = {'V1': ((Wz - U.c) * (W + U.b + 1), ((U.b + 1) * (W * U.c + U.c + 1), (U.b + 1) * (Wz - U.c))), 'V4': (Wz * (Wz - U.b * (U.c + 1)), (-U.b * Wz * (U.c + 1), 0)),
       'V5': (Wz * (Wz - U.c), (W * U.b * U.c + W * U.c + U.c + 1, Wz - U.c)), 'V7': (Wz ** 2, (U.b * Wz * (U.c + 1), 0)),
       'V8': (Wz * (Wz - U.b * U.c), (-U.c * ((U.b + 1) * Wz + 1), Wz - U.b * U.c)), 'V9': (Wz * (Wz - U.b * U.c - 2 * U.c), (-U.b * U.c * Wz, -U.b * (Wz - U.c))),
       'V10': (Wz * (Wz - U.b * U.c - 2 * U.c), (-U.b * U.c, -U.b * U.c * Wz))}
Upos = {}
for k_, v_ in cs88['u'].items():
    t_ = tuple(sp.sympify(x, locals={'a': U.a, 'b': U.b, 'c': U.c, 'W': W}) for x in k_.split('|'))
    Upos[k_] = (t_, v_['mode'])
nfound = 0
for nmv, (sfv, (u1v, u2v)) in TS4.items():
    for mir in (0, 1):
        a1, a2 = (u1v, u2v) if mir == 0 else (u2v, u1v)
        hits = [md for (f_, x1, x2), md in Upos.values() if sp.expand(f_ * sp.expand(sfv) ** 0) != 0 and sp.cancel(f_ / sp.expand(sfv)).is_number
                and sp.cancel(f_ / sp.expand(sfv)) > 0 and sp.expand(x1 - sp.cancel(f_ / sp.expand(sfv)) * a1) == 0 and sp.expand(x2 - sp.cancel(f_ / sp.expand(sfv)) * a2) == 0]
        check(len(hits) >= 1 and all(md != 'open' for md in hits), f'S81: {nmv} (mirror {mir}) is a certified U part')
        nfound += 1
led.append(dict(id='VX-S81', status='ANALYTIC_PROOF', what=f'the hull vertices V1, V4, V5, V7, V8, V9, V10 of Table S4 and their mirrors ({nfound}) are U parts of the class certified for (C1) (S88-UPARTS): Propositions S80 (V4, V7) and S81 for them'))
print(f'COVERAGE ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- CERT
vc = json.load(gzip.open(os.path.join(R_, 'certificates', 'vertex_cert.json.gz'), 'rt'))
check(set(vc) == set(vert), 'CERT: the certificate file covers exactly the 32 parts')
loc = {'a': U.a, 'b': U.b, 'c': U.c, 'W': W}
subs_u, subs_d = U.subdomains(), D.subdomains2()
nineq = 0
for key in vert:
    u = tuple(sp.sympify(x, locals=loc) for x in key.split('|'))
    rec = vc[key]
    plan = [(subs_u[0], subs_d[0])] if rec['domain'] == 'base' else list(zip(subs_u[1:], subs_d[1:]))
    check(rec['certs'] is not None and set(rec['certs']) == {p[0][0] for p in plan}, f'CERT: domains of {key[:30]}')
    for (nm, *su), (nm2, *sd) in plan:
        items = list(VX.inequalities(T, u, su, sd))
        cl = rec['certs'][nm]
        check(len(items) == len(cl), f'CERT: number of inequalities for {key[:30]} on {nm}')
        for (k_, kind, polys, G, pcs, reg), (ks, alt, cert) in zip(items, cl):
            check(list(map(str, k_)) == ks and 0 <= alt < len(polys), 'CERT: key')
            gfn = U.generators if reg == 'U' else D.generators2
            check(VX.check_cert(polys[alt], G, gfn, pcs, cert, reg), f'CERT: {key[:30]} {nm} {ks}')
            nineq += 1
led.append(dict(id='VX-CERT', status='ANALYTIC_PROOF', what=f'(C1) for the 32 vertex-type U parts: {nineq} inequalities (stops tau = L - 2, 0, 1..T; both parities) certified exactly'))
print(f'CERT {nineq} ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- CROSS (exact h on explicit paths; not proof)
Hf = [(sp.lambdify(n, y1), sp.lambdify(n, y2)) for _, y1, y2 in H0]
LT = [(sp.lambdify(n, g), sp.lambdify(n, a_), sp.lambdify(n, b_)) for g, a_, b_ in CHAIN + OTHER]


def h_exact(ns, d):
    hp = max(Fr(y1(ns[0])) * d[0] + Fr(y2(ns[0])) * d[1] for y1, y2 in Hf)
    hm = max(-Fr(y1(ns[0])) * d[0] - Fr(y2(ns[0])) * d[1] for y1, y2 in Hf)
    for nt in ns[1:]:
        cp, cm = [], []
        for g, a_, b_ in LT:
            gv, ov = g(nt), a_(nt) * d[0] + b_(nt) * d[1]
            cp.append((gv * hp if gv >= 0 else -gv * hm) + ov)
            cm.append((gv * hm if gv >= 0 else -gv * hp) - ov)
        hp, hm = max(cp), max(cm)
    return hp


ncross = 0
rng = random.Random(2028)
for _ in range(40):
    T_ = rng.choice([4, 5, 6, 7])
    ns = [rng.randint(1, 4) for _ in range(T_ + 1)]               # tiers 0..L (L = T); prefix tiers 0..L - 2
    Wv = 2 * int(max([r_[0] for r_ in domains.rule(ns)] + [be for be, de in h1.Path([('t', x - 1) for x in ns]).forms().values()]))
    for key in vert[:8]:
        u = tuple(sp.sympify(x, locals=loc) for x in key.split('|'))
        val = [Fr(sp.Rational(e.subs({U.b: ns[-2], U.c: ns[-1], W: Wv}))) for e in u]
        hv = h_exact(ns[:-2], (-val[1], -val[2]))
        check(val[0] - hv >= 0, 'CROSS: (C1) on an explicit path')
        ncross += 1
led.append(dict(id='VX-CROSS', status='NUMERIC_CHECK', what=f'(C1) with the exact h_(L-2) on {ncross} explicit (path, part) pairs at W = 2 max beta (not proof)'))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_vertex.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
