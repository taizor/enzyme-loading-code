"""v2.25: Lemma S136 and Proposition S137 (closed words without a rise, every T), independently of code/ (notes/S137.md).

    python3 review/verifiers/verify_s137.py

RULE     the rule forms of Theorem 25 (lib/domains.rule): c_i >= 1, d_i >= 0 (induction steps) and
         beta_i - 3 n_i Pi_{i-1} M_i = n_i M_i (c_i (n_L - 1) + d_i (2 n_L - 1)) + S_i >= 0 (M_i = pr(i + 1, L - 1)); with
         W + 1 > beta_i (S113-WSTAR): W >= 3 n_t on every tier and W >= n_s (2 Pi_{s-1} + 1) for every entry tier s.
BOXE     Lemma S136 (c): an alive K row at the cut L - 1 has c = +-1 and e = D_1 - |D_2| >= 1: entries by C1 (|g| <= n,
         a - |b| >= -(2n - 1)) with |y_1| + |y_2| <= 2 Pi - 1 (U-DIAG, PREM-SIDED at M = m), by a first letter (y_1 - |y_2| >=
         -(2 n_0 - 1)), carriers (g <= n - 1, |v_1| + |v_2| <= 2n) map e to >= (W - n + 1) e - 2n >= 1. Hence the K term is
         >= t_K1 - |t_c| when t_K1 >= |t_K2| (and = Lambda t_K1 for u_K); the P row is the mirror.
KP       every K row and mirrored P row of the 42 level-1 last generators: t_K1 >= |t_K2| and t_K1 >= |t_c| (both parities).
UCERT    (C1) at the cut L - 1 for the 6 U-only and 16 mixed U parts (8 pieces of h_{L-1}).
ALIVE    the 8 other mixed generators: s_f - h_{L-1}(-s_U) + t_K1 - |t_c| >= 0 for the K row and for the P row.
DEAD     the same 8: s_f >= C_tau for the dead chains of DEAD-BELLMAN ended at the cut L - 1, every stop tier (0, 1..T, L - 2,
         L - 1), both stop branches, both orders of u_1, u_2 (u >= 0 checked).
COVERAGE the 42 level-1 last generators (database, generator list): 24 mixed, 12 K/P-only (s_f = 0), 6 U-only.
Writes review/out/ledger_s137.json.
"""
import gzip, json, os, random, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import core_d as K
import domains
import uparts as U
import deadparts as D
import cut1 as C1

t00 = time.time()
led = []
n, W = K.n, K.W
db = K.load_db()
SL = K.singles(db)
cert = json.load(gzip.open(os.path.join(R_, 'certificates', 's137_cert.json.gz'), 'rt'))
uN = sp.Symbol('uN', nonnegative=True)


def nn(e, vars_):
    e = sp.expand(e)
    return e == 0 or all(x >= 0 for x in sp.Poly(e, *vars_).coeffs())


# ---------------------------------------------------------------- RULE
cc, dd, nt = sp.symbols('cc dd nt', nonnegative=True)
for iodd in (0, 1):            # c_{i+1} = (n_i + 1) c_i - (-1)^i, d_{i+1} = (n_i + 1) d_i + (-1)^i; c_i >= 1, d_i >= [i >= 1]
    sgn = -1 if iodd else 1
    check(nn((nt + 2) * (1 + cc) - sgn - 1, (nt, cc)), 'RULE: c_{i+1} >= 1')
    dlow = 1 if iodd else 0
    check(nn((nt + 2) * (dlow + dd) + sgn - 1, (nt, dd)), 'RULE: d_{i+1} >= 1')
Pi_, M_, nL_, S_ = sp.symbols('Pi_ M_ nL_ S_', nonnegative=True)
beta = nt * ((Pi_ - dd) * M_ * (nL_ + 2) + 2 * dd * M_ * (nL_ + 1)) + S_
check(sp.expand(beta - 3 * nt * Pi_ * M_ - (nt * M_ * ((Pi_ - dd) * (nL_ - 1) + dd * (2 * nL_ - 1)) + S_)) == 0, 'RULE: beta - 3 n Pi M identity')
rnd = random.Random(1)
for _ in range(200):                      # the formula above is lib/domains.rule (cross-check)
    ns = [rnd.randint(1, 5) for _ in range(rnd.randint(3, 9))]
    L = len(ns) - 1
    d = 0
    for i, (be, de) in enumerate(domains.rule(ns)):
        Pi = domains.pr(ns, 0, i - 1)
        M = domains.pr(ns, i + 1, L - 1)
        S = be - ns[i] * ((Pi - d) * M * (ns[L] + 2) + 2 * d * M * (ns[L] + 1))
        check(Pi - d >= 1 and d >= (1 if i else 0) and S >= 0 and be >= 3 * ns[i] * Pi * M, 'RULE cross-check')
        d = (ns[i] + 1) * d + (-1) ** i
# consequences (Pi_{i-1} >= 2 for i >= 1, M >= 2 for i <= L - 2): W > beta - 1 >= 3 n Pi M - 1
Pm, nm_ = sp.symbols('Pm nm_', nonnegative=True)              # Pi = 2 + Pm, n = 1 + nm_
nv, Pv = 1 + nm_, 2 + Pm
check(nn(6 * nv * Pv - 1 - nv * (2 * Pv + 1) - 1, (nm_, Pm)), 'RULE: 6 n Pi - 1 >= n (2 Pi + 1) + 1 (entry tiers <= L - 2)')
check(nn(3 * nv * Pv - 1 - nv * (2 * Pv + 1), (nm_, Pm)), 'RULE: 3 n Pi - 1 >= n (2 Pi + 1) (entry tier L - 1)')
check(nn(3 * nv * 1 * 2 - 1 - 2 * nv, (nm_,)), 'RULE: tier 0, W > 6 n_0 - 1 >= 2 n_0')
check(nn(3 * nv * 2 - 1 - 3 * nv, (nm_,)), 'RULE: W >= 3 n on every tier')
led.append(dict(id='S137-RULE', status='ANALYTIC_PROOF', what='rule forms: c_i >= 1, d_i >= 0, beta_i >= 3 n_i Pi_{i-1} M_i; W >= 3 n_t and W >= n_s (2 Pi + 1) at every entry'))
print(f'RULE ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- BOXE (Lemma S136 (c))
for nm, (g, a_, b_, M1, M2, rid) in SL.items():
    gg, aa, bb = (sp.expand(x.subs(n, 1 + uN)) for x in (g, a_, b_))
    if nm[:2] == 'C1':
        check(nn(1 + uN - gg, (uN,)) and nn(1 + uN + gg, (uN,)), f'BOXE: |g| <= n for {nm}')
        check(any(nn(aa - s * bb + 2 * (1 + uN) - 1, (uN,)) for s in (1,)) and nn(aa + bb + 2 * (1 + uN) - 1, (uN,)) and nn(aa - bb + 2 * (1 + uN) - 1, (uN,)),
              f'BOXE: a - |b| >= -(2n - 1) for {nm}')
    if nm[:2] == 'C0':
        check(nn(uN - gg, (uN,)) and all(nn(2 * (1 + uN) - (s1 * aa + s2 * bb), (uN,)) for s1 in (1, -1) for s2 in (1, -1)),
              f'BOXE: g <= n - 1, |a| + |b| <= 2n for {nm}')
nK = 0
for r in db['types']['first']:
    E = K.s53(r)
    v = [sp.expand(E.get(('001001', c_), 0)) for c_ in K.L1]
    if v[0] == 1 and v[3] == 1:                 # K part (1, W + y_1, y_2)
        nK += 1
        y1, y2 = (sp.expand(x.subs(n, 1 + uN)) for x in (v[1], v[2]))
        check(nn(y1 - y2 + 2 * (1 + uN) - 1, (uN,)) and nn(y1 + y2 + 2 * (1 + uN) - 1, (uN,)), f'BOXE: y_1 - |y_2| >= -(2 n_0 - 1) for {r["id"]}')
check(nK == 3, 'BOXE: three first letters with a K part')
# entry: e >= W - n (2 Pi - 1) - (2n - 1) = W - n (2 Pi + 1) + 1 >= 1 by RULE; carrier: e' >= (W - n + 1) e - 2n >= 1 for e >= 1, W >= 3n
ee, Ws = sp.symbols('ee Ws', nonnegative=True)                 # e = 1 + ee, W = 3n + Ws
check(nn((3 * nv + Ws - nv + 1) * (1 + ee) - 2 * nv - 1, (nm_, ee, Ws)), 'BOXE: carrier step keeps e >= 1')
# K term: c t_c + D.t_K >= t_K1 - |t_c| when t_K1 >= |t_K2|, D_1 - |D_2| >= 1, c = +-1 (or c = 0, D = (Lambda, 0))
t1, t2a, tca, D2a, ex = sp.symbols('t1 t2a tca D2a ex', nonnegative=True)   # t_K1 = t2a + t1, D_1 = 1 + D2a + ex
D1 = 1 + D2a + ex
check(nn(D1 * (t2a + t1) - D2a * t2a - tca - ((t2a + t1) - tca), (t1, t2a, tca, D2a, ex)), 'BOXE: K term >= t_K1 - |t_c|')
led.append(dict(id='S136-BOXE', status='ANALYTIC_PROOF', what='Lemma S136 (c): alive K row at the cut L - 1: c = +-1, D_1 - |D_2| >= 1; K term >= t_K1 - |t_c| when t_K1 >= |t_K2|'))
print(f'BOXE ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- certificates
syms = {'a': U.a, 'b': U.b, 'c': U.c, 'W': W}
base = (1 + U.A, 1 + U.B, 1 + U.C)
base2 = (1 + D.A2, 1 + D.B2, 1 + D.C2)


def chk(F, gens, mult):
    return isinstance(mult, list) and all(0 <= k < len(gens) for k, _, _ in mult) and U.check_mult(F, gens, [tuple(x) for x in mult])


stat = {'kp': 0, 'c1': 0, 'alive': 0, 'dead': 0}
for key in sorted(cert):
    rec = cert[key]
    t = tuple(sp.sympify(x, locals=syms) for x in key.split('|'))
    hasU = any(e != 0 for e in t[1:3])
    for todd in (0, 1):
        f = U.forms(*base, todd)
        v = [U.tofl(x, *base, f['fW']) for x in t]
        rows = [(sc, k1, k2) for sc, k1, k2 in [(v[3], v[4], v[5]), (v[6], v[8], v[7])] if any(not x.is_zero() for x in (sc, k1, k2))]
        check(len(rec['kp'][todd]) == len(rows), f'KP: rows of {rec["ids"]}')
        for (sc, k1, k2), (m1, m2) in zip(rows, rec['kp'][todd]):
            check(chk(k1 - U.absp(k2), U.generators(f['G'], []), m1) and chk(k1 - U.absp(sc), U.generators(f['G'], []), m2), f'KP: {rec["ids"]}')
            stat['kp'] += 1
        if not hasU:
            check(v[0].is_zero(), f'COVERAGE: K/P-only generator {rec["ids"]} has s_f = 0')
    if not hasU:
        continue
    if rec['c1'] is not None:
        for todd in (0, 1):
            f = U.forms(*base, todd)
            sf, s1, s2 = (U.tofl(x, *base, f['fW']) for x in t[0:3])
            _, (X3, Z3, P3) = C1.levels(f, base[0], base[1], todd)
            pcs = U.pieces(-s1, -s2, X3, Z3, P3, todd)
            check(len(rec['c1'][todd]) == len(pcs), 'UCERT: pieces')
            for (pn, bnd, pc), m in zip(pcs, rec['c1'][todd]):
                check(chk(sf - bnd, U.generators(f['G'], pc), m), f'UCERT: {rec["ids"]}')
        stat['c1'] += 1
        continue
    check(rec['alive'] is not None and rec['dead'] is not None, f'ALIVE: missing certificate {rec["ids"]}')
    k = 0
    for todd in (0, 1):
        f = U.forms(*base, todd)
        v = [U.tofl(x, *base, f['fW']) for x in t]
        sf, s1, s2 = v[0:3]
        _, (X3, Z3, P3) = C1.levels(f, base[0], base[1], todd)
        pcs = U.pieces(-s1, -s2, X3, Z3, P3, todd)
        for rowc, (sc, k1, k2) in zip(rec['alive'][todd], ((v[3], v[4], v[5]), (v[6], v[8], v[7]))):
            check(len(rowc) == len(pcs), 'ALIVE: pieces')
            for (pn, bnd, pc), m in zip(pcs, rowc):
                check(chk(sf - bnd + k1 - U.absp(sc), U.generators(f['G'], pc), m), f'ALIVE: {rec["ids"]}')
        check(U.nonneg(s1) and U.nonneg(s2), f'DEAD: u >= 0 for {rec["ids"]}')
        for (pn, Mx, mn, pc), cl in zip(D.dead_pieces(s1, s2), rec['dead'][k]):
            ch = C1.dead_chains_cut(f, base[0], base[1], todd, Mx, mn)
            check(len(cl) == len(ch), 'DEAD: chains')
            for (nmC, C), m in zip(ch, cl):
                check(chk(sf - C, U.generators(f['G'], pc), m), f'DEAD: {rec["ids"]} {nmC}')
        k += 1
        for tauodd in (0, 1):
            f2 = D.tau_forms(*base2, todd, tauodd)
            sf2, u1, u2 = (D.tofl2(x, *base2, f2['fW']) for x in t[0:3])
            check(U.nonneg(u1) and U.nonneg(u2), 'DEAD: u >= 0 (tau variables)')
            for (pn, Mx, mn, pc), cl in zip(D.dead_pieces(u1, u2), rec['dead'][k]):
                ch = C1.dead_chains_tau(f2, base2[0], base2[1], Mx, mn, tauodd)
                check(len(cl) == len(ch), 'DEAD: chains (tau)')
                for (nmC, C), m in zip(ch, cl):
                    check(chk(sf2 - C, D.generators2(f2['G'], pc), m), f'DEAD: {rec["ids"]} {nmC}')
            k += 1
    stat['alive'] += 1
    stat['dead'] += 1
led.append(dict(id='S137-KP', status='ANALYTIC_PROOF', what=f'{stat["kp"]} (row, parity) checks: t_K1 >= |t_K2|, t_K1 >= |t_c| for the 36 generators with K or P parts'))
led.append(dict(id='S137-UCERT', status='ANALYTIC_PROOF', what=f'(C1) at the cut L - 1 for {stat["c1"]} U parts (6 U-only, 16 mixed)'))
led.append(dict(id='S137-COUPLED', status='ANALYTIC_PROOF', what=f'{stat["alive"]} mixed generators without (C1): alive words (K and P rows) and dead words (chains at the cut L - 1, every stop tier)'))
print(f'CERT {stat} ({time.time() - t00:.0f}s)', flush=True)
# ---------------------------------------------------------------- COVERAGE
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
G = set(gc['types']['last']['generators'])
keys = {}
for r in db['types']['last']:
    if r['id'] in G and K.ncols(r) == 3:
        E = K.s53(r)
        t = tuple(sp.expand(sp.sympify(E.get((s, '111111'), 0)).subs(n, U.c)) for s in K.L1)
        if any(e != 0 for e in t):
            keys.setdefault('|'.join(str(e) for e in t), []).append(r['id'])
check(set(keys) == set(cert) and all(sorted(keys[k]) == cert[k]['ids'] for k in keys), 'COVERAGE: the 42 level-1 last generators = the certificate file')
kinds = {}
for k in keys:
    t = k.split('|')
    u = any(x != '0' for x in t[1:3]); kp = any(x != '0' for x in t[3:9])
    kinds[k] = 'mixed' if u and kp else ('U-only' if u else 'K/P-only')
from collections import Counter
cnt = Counter(kinds.values())
check(len(keys) == 42 and cnt == Counter({'mixed': 24, 'K/P-only': 12, 'U-only': 6}), f'COVERAGE: classes {dict(cnt)}')
led.append(dict(id='S137-COVERAGE', status='ANALYTIC_PROOF', what='42 level-1 last generators: 24 mixed, 12 K/P-only, 6 U-only (the paper\'s classes)'))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_s137.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
