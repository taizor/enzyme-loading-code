"""Independent verifier (v2.6): shared-enzyme motifs by the General Kernel Reduction Lemma.

Proposition 11 (parallelP, sibP at W = 1), Corollary 26 (the dual -> dual module with a shared phosphatase at W = 7,
standalone and with its input kinase E1 clamped) and Proposition 16 (3-site -> single with a shared phosphatase: W = 7 on
the 14 flux-direction patterns whose three upstream steps are not all reversed, W = 3 + sqrt 19 on the other 2).
Everything is recomputed from the reactions (review/lib/shared.py, compose.py; nothing under code/):
  1. per network: laws, rank, the kernel (S K~ R~ = 0) and kappa = (-1)^r prod sigma prod D, the instance of the lemma;
  2. F = det(L X R~(v, alpha)) after x_E = u_E + W * (all complexes of E) with W symbolic; every coefficient multi-affine
     (per step v-block and per alpha); its SHA-256 equals the certificate's;
  3. the plan is derived here (patterns: one sign per step, 2^4 = 16, distinct, their boxes cover [-1, 1]^4; the fully
     reversed rule: all three upstream steps reversed -> 3 + sqrt 19, else 7) and must equal the certificate's;
  4. every coefficient >= 0 at every vertex of every box times the alpha cube, signs exact (integers; Q(sqrt 19) by
     a^2 versus 19 b^2); the zero sets equal the certificate's;
  5. controls: the test fails just below each bound (sibP 9/10; sharedPdd 69/10; the fully reversed patterns at 7 and
     at 147/20 < 3 + sqrt 19), and the critical coefficient there carries the factor W^2 - 6W - 10;
  6. the scope of Proposition 11 (row P9_scope): the exact steady state of a 3-site and a single cycle sharing P with
     loadings <= 1 has F < 0, and the same construction with two single cycles has F > 0 (F has the sign of
     (-1)^r e_r prod x by the lemma);
  7. unit checks of the Q(sqrt 19) sign.
Writes review/out/ledger_shared.json. (--only KEY,KEY checks some cases for the negative tests and writes nothing.)
"""
import hashlib, json, os, sys, time
from fractions import Fraction
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import itertools
import sympy as sp
from exact import check, exact_set_match
from compose import Net, ring, names_of, check_factorization_flint
from shared import (MOTIFS, CASES, network, F_W, coefficient_table, multiaffine, patterns, box_vertices, all_vertices,
                    certify_plan, exact_signs, canonical, mono_name, values_in_W)
from qsqrt import QS, eval_poly

t0 = time.time()
cert = json.load(open(os.path.join(R_, 'certificates', 'shared.json')))['cases']
keys = [f'{n}/{"".join(c) or "none"}' for n, c, _ in CASES]
exact_set_match({k: 1 for k in keys}, {k: 1 for k in cert}, 'cases of the certificate')
ONLY = sys.argv[sys.argv.index('--only') + 1].split(',') if '--only' in sys.argv else None   # tests only: no verdict

# 7. Q(sqrt 19)
for (a, b), s in {(5, -1): 1, (4, -1): -1, (-5, 1): -1, (-4, 1): 1, (0, 0): 0, (0, -1): -1, (3, 0): 1, (-3, -1): -1, (2, 1): 1}.items():
    check(QS(a, b).sign() == s, f'sign of {a} + {b} sqrt 19')
check(eval_poly([-10, -6, 1], QS(3, 1)) == QS(0, 0), '3 + sqrt 19 is a root of W^2 - 6W - 10')
check(QS(Fraction(1, 2), Fraction(-1, 9)).sign() == 1 and QS(Fraction(-1, 2), Fraction(1, 9)).sign() == -1 and QS(Fraction(-1, 2), Fraction(1, 8)).sign() == 1, 'fractions')


def my_plan(name, N):
    if name in ('parallelP', 'sibP'):
        return [('all', all_vertices(N), 1)]
    if name == 'sharedPdd':
        return [('all', all_vertices(N), 7)]
    up = [i for i, st in enumerate(N.steps) if st[0] == 'A']
    pats = list(itertools.product((1, -1), repeat=len(N.steps)))
    check(len(pats) == 16 and len(set(pats)) == 16 and len(up) == 3, '16 distinct patterns, three upstream steps')
    rev = [p for p in pats if all(p[i] == -1 for i in up)]
    check(len(rev) == 2 and len(pats) - len(rev) == 14, '14 + 2 patterns')
    cover = set()
    for p in pats:
        cover |= set(box_vertices(N, p))
    check(cover == set(itertools.product((-1, 0, 1), repeat=4)), 'the 16 closed boxes cover [-1, 1]^4 (grid of their vertices)')
    return [(','.join(map(str, p)), box_vertices(N, p), QS(3, 1) if p in rev else 7) for p in pats]


led = []
for (name, cl, rule), key in zip(CASES, keys):
    if ONLY and key not in ONLY:
        continue
    t1 = time.time()
    N = network(name, cl)
    ctx = ring(names_of(N) + ['W'])
    check_factorization_flint(N, ctx)
    F = F_W(N, ctx)
    tab, pn, cn = coefficient_table(N, F, ctx)
    check(multiaffine(N, tab), f'{key}: multi-affine coefficients')
    c = cert[key]
    check(c['species'] == N.species and c['free'] == N.free and c['r'] == N.r and c['k'] == N.k, f'{key}: header')
    check(c['n_coefficients'] == len(tab) and c['sha256'] == hashlib.sha256(canonical(tab, pn, cn).encode()).hexdigest(),
          f'{key}: coefficients differ from the certificate')
    plan = my_plan(name, N)
    check([(p['label'], p['W']) for p in c['plan']] == [(l, str(W)) for l, _, W in plan], f'{key}: plan (patterns and W)')
    res, vals, pts, ks = certify_plan(N, tab, plan)
    for r, p in zip(res, c['plan']):
        check(r['negative'] == 0, f'{key} {r["label"]}: a coefficient is negative at a vertex')
        check(r['points'] == p['points'] and sorted(mono_name(ks[i], cn) for i in r['zero']) == p['zero'],
              f'{key} {r["label"]}: points or zero set differ from the certificate')
    # 5. controls just below the bounds
    ctrl = {'sibP': Fraction(9, 10), 'sharedPdd': Fraction(69, 10)}
    if name in ctrl:
        r2, *_ = certify_plan(N, tab, [(l, vp, ctrl[name]) for l, vp, _ in plan])
        check(sum(r['negative'] for r in r2) > 0, f'{key}: the test must fail at W = {ctrl[name]}')
    if name == 'sharedP31':
        rv = [(l, vp, W) for l, vp, W in plan if isinstance(W, QS)]
        for w in (7, Fraction(147, 20)):
            r2, *_ = certify_plan(N, tab, [(l, vp, w) for l, vp, _ in rv])
            check(all(r['negative'] > 0 for r in r2), f'fully reversed patterns must fail at W = {w}')
        Wsym = sp.Symbol('W')
        r0 = [r for r in res if isinstance(r['W'], QS)]
        for r in r0:
            for i in r['zero']:
                polys = {tuple(int(z) for z in vals[i, j, :]) for j in range(len(pts))}
                crit = [p for p in polys if eval_poly(list(p), QS(3, 1)).sign() == 0 and any(p)]
                check(crit and all(sp.rem(sum(z * Wsym ** k for k, z in enumerate(p)), Wsym ** 2 - 6 * Wsym - 10, Wsym) == 0
                                   for p in crit), 'critical factor W^2 - 6W - 10')
    npts = sum(r['points'] for r in res)
    led.append(dict(id=f'SH-{key}', status='INDEPENDENT_CERTIFICATE_VERIFIED',
                    what=f'{key}: (I) with {rule}: {len(tab)} coefficients of the {N.k} x {N.k} kernel determinant, multi-affine, '
                         f'>= 0 at {npts} vertex points (exact signs)'))
    print(f'{key:16s} k={N.k} {len(tab):5d} coefficients, {len(plan):2d} boxes, {npts:6d} points: all >= 0 ({time.time() - t1:.0f}s)', flush=True)

if ONLY:
    print(f'PARTIAL CHECK PASSED for {ONLY} (not a verification: no ledger written)')
    sys.exit(0)
# 6. the scope of Proposition 11: exact steady states (every reaction: forward 101/100, backward 1/100)
def F_at(fam, routes, conc):
    N = Net(fam, routes)
    fk, bk = Fraction(101, 100), Fraction(1, 100)
    sig = fk + bk
    al = {N.al[c]: sp.Rational(fk / sig) for c in N.cpl}
    phi, beta = fk * fk / sig, bk * bk / sig
    sub = dict(al)
    for st in N.steps:
        kin, pho = N.step_routes(st)
        D = len(kin) * beta + len(pho) * phi
        for c in kin:
            sub[N.v[c]] = sp.Rational(1 / D)                 # J = f - b = 1 on every route
    X = sp.diag(*[sp.Rational(conc[s]) for s in N.species])
    val = (N.L * X * N.kernel().subs(sub)).det()
    load = {e: sum(Fraction(conc[c]) for c in N.cpl if c.split(':')[0] == e) / Fraction(conc[e])
            for e in {c.split(':')[0] for c in N.cpl}}
    return val, load
R = Fraction
c = {'E': R(51, 50), 'F': R(1), 'P': R(10), 'A0': R(1, 100), 'A1': R(1, 100), 'A2': R(1, 100), 'A3': R(10), 'B0': R(1), 'B1': R(1),
     'E:A0': R(1), 'E:A1': R(1, 100), 'E:A2': R(1, 100), 'P:A1': R(1, 100), 'P:A2': R(1, 100), 'P:A3': R(1, 100),
     'F:B0': R(1, 100), 'P:B1': R(1, 100)}
A = ['A0', 'A1', 'A2', 'A3']
routes = [r for i in range(3) for r in (('E', A[i], A[i + 1]), ('P', A[i + 1], A[i]))] + [('F', 'B0', 'B1'), ('P', 'B1', 'B0')]
v1, l1 = F_at({'A': A, 'B': ['B0', 'B1']}, routes, c)
check(v1 < 0 and max(l1.values()) <= 1, '3-site + single sharing P: wrong sign at loadings <= 1')
c2 = {'E': R(1), 'F': R(1), 'P': R(10), 'A0': R(1, 100), 'A1': R(10), 'B0': R(1), 'B1': R(1), 'E:A0': R(1), 'P:A1': R(1, 100),
      'F:B0': R(1, 100), 'P:B1': R(1, 100)}
v2, l2 = F_at({'A': ['A0', 'A1'], 'B': ['B0', 'B1']}, [('E', 'A0', 'A1'), ('P', 'A1', 'A0'), ('F', 'B0', 'B1'), ('P', 'B1', 'B0')], c2)
check(v2 > 0, 'two single cycles sharing P: stable sign')
print(f'scope of Proposition 11: 3-site + single F = {float(v1):.4g} < 0 (loadings {sorted(str(x) for x in l1.values())}); '
      f'single + single F = {float(v2):.4g} > 0', flush=True)
led += [
    dict(id='SH-LEMMA', status='ANALYTIC_PROOF',
         what='General Kernel Reduction Lemma (review/notes/GENERAL_KERNEL_LEMMA.md): kernel, kappa = (-1)^r prod sigma prod D, '
              'product structure of (v, alpha), multi-affinity; its instance checked exactly for every network here'),
    dict(id='SH-P31-PATTERNS', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
         what='16 flux-direction patterns of sharedP31 enumerated, distinct, covering [-1,1]^4; 14 + 2 classification; '
              'the 2 fully reversed fail at 7 and at 147/20; critical factor W^2 - 6W - 10'),
    dict(id='SH-QSQRT', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED', what='exact sign in Q(sqrt 19) (unit cases)'),
    dict(id='SH-SCOPE', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
         what='scope of Proposition 11: 3-site + single sharing P has F < 0 at an exact steady state with loadings <= 1; '
              'two single cycles F > 0'),
]
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_shared.json'), 'w'), indent=1)
print(f'VERIFIED: {len(keys)} shared-enzyme cases, the pattern rule, the scope counterexample ({time.time() - t0:.0f}s)')
