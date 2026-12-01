"""Independent verifier: the module certificates of Theorem 7 by low-dimensional kernel determinants (Phase B).

For every module (single, dual and 3-site cycles; the two-kinase modules conv1, prime, convdual) and every input mode,
from the reaction list alone (review/lib/modkernel.py; nothing under code/):
  1. laws: L S = 0, rank L = k (independent laws), rank S = r = N - k;
  2. kernel: S K~ R~ = 0 at every steady state (one-way fluxes symbolic), where R~ has the rows
     z_{E:S} = z_E + alpha z_S + (1 - alpha) z_Q and z_Q - z_S = sum_K v_K (z_K - z_P), v_K = J_K / D;
     R~[free, :] = I, so R~ has full column rank k;
  3. factorization: kappa = det (S K~)[dep, dep] = (-1)^r prod_routes sigma prod_steps D, an exact identity; with
     L[:, free] = I this gives (Theorem 1, Lemma 2) (-1)^r e_r(M) prod x = prod sigma prod D * F, F = det(L X R~(v, alpha)),
     and kappa != 0 gives rank S K~ = r, so R~ spans the kernel. sigma, D > 0: the sign normalization is exact;
  4. structure: R~ = A0 + sum over steps of c_step w_step^T (one rank-one update per step), so every coefficient of F is
     affine in the v's of each step and in each alpha (checked on every coefficient);
  5. realizable set: per step the open interval (one kinase) or the open hexagon (two kinases), times (0, 1) for every
     alpha (analytic; the construction is checked exactly near every vertex); hence (I) <=> every coefficient of F, after
     x_E = u_E + W sum x_{E:C}, is >= 0 at every vertex of the closure; all vertex values are recomputed here;
  6. detailed balance (v = 0): every coefficient is positive, as Q > 0 there (Horn and Jackson; Lemma 3);
  7. clamped modes: F of the network with the kinase chemostatted equals the standalone matrix with that kinase's law
     row and kernel column deleted (the D_c of Lemma 8);
  8. the stored certificate review/certificates/modules.json equals the recomputation, coefficient by coefficient.
Writes review/out/ledger_modules.json. (--only KEY,KEY checks some modes for the negative tests and writes nothing.)
"""
import json, os, sys, time
from fractions import Fraction

R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check, exact_set_match
from modkernel import (Module, MODULES, MODES, WEIGHT, kernel_polynomial, multiaffine_ok, vertices, evaluate, poly_str,
                       rank_one_structure, realizability_checks, relabel_image)

cert = json.load(open(os.path.join(R_, 'certificates', 'modules.json')))['modules']
modes = {f'{n}/{"".join(c) or "none"}': (n, tuple(c)) for n in MODULES for c in MODES[n]}
keys = list(modes)
exact_set_match({k: 1 for k in keys}, {k: 1 for k in cert}, 'modules and modes of the certificate')
ONLY = sys.argv[sys.argv.index('--only') + 1].split(',') if '--only' in sys.argv else None   # tests only: no verdict
if ONLY:
    keys = [k for k in keys if k in ONLY]
led = []
t_all = time.time()


def kernel_and_factor(M):
    check((M.L * M.S).is_zero_matrix, 'L S = 0')
    check(M.L.rank() == M.k and M.S.rank() == M.r and M.r == M.N - M.k, 'laws independent, rank S = N - k')
    fl = M.rates()
    A = M.S * M.Ktilde(fl)
    Rk = M.kernel().subs(M.v_in_rates(fl))
    fi = [M.idx[s] for s in M.free]
    check(Rk.extract(fi, list(range(M.k))) == sp.eye(M.k), 'R~[free, :] = I')
    check(M.L.extract(list(range(M.k)), fi) == sp.eye(M.k), 'L[:, free] = I')
    for e in A * Rk:
        check(sp.expand(sp.numer(sp.together(e))) == 0, 'S K~ R~ = 0')
    T = [M.idx[s] for s in M.dep]
    kap = A.extract(T, T).det(method='berkowitz')
    prod = sp.Mul(*[fl[c]['sigma'] for c in M.cpl]) * sp.Mul(*[M.D_of_step(st, fl) for st in M.steps])
    check(sp.expand(sp.numer(sp.together(kap - (-1) ** M.r * prod))) == 0, 'kappa = (-1)^r prod sigma prod D')


n_coef = n_vert = 0
for key in keys:
    t0 = time.time()
    name, cl = modes[key]
    M = Module(name, cl)
    kernel_and_factor(M)
    rank_one_structure(M)
    W = WEIGHT[name]
    co = kernel_polynomial(M, W)
    check(multiaffine_ok(M, co), 'multi-affine coefficients')
    cn = [str(z) for z in M.cvars]; pn = [str(z) for z in M.pvars]
    table = {poly_str({m: 1}, cn).replace('1*', '', 1): poly_str(d, pn) for m, d in co.items()}
    c = cert[key]
    check(c['W'] == W and c['species'] == M.species and c['free'] == M.free and c['r'] == M.r and c['k'] == M.k,
          f'{key}: header of the certificate')
    exact_set_match(table, c['coefficients'], f'{key}: coefficients')
    V = vertices(M)
    check(len(V) == c['n_vertices'], f'{key}: vertex count')
    mins = {}
    for m, d in co.items():
        mv = min(evaluate(d, p) for p in V)
        check(mv >= 0, f'{key}: a coefficient is negative at a vertex')
        mins[poly_str({m: 1}, cn).replace('1*', '', 1)] = str(mv) if isinstance(mv, Fraction) else mv
    check(mins == c['minimum'], f'{key}: stored minima')
    nv = len(M.v)
    for a in vertices(M):
        if any(a[:nv]):
            continue
        pt = a[:nv] + tuple(Fraction(1, 2) for _ in a[nv:])
        check(all(evaluate(d, pt) > 0 for d in co.values()), f'{key}: detailed balance')
        break
    if cl:
        S0 = Module(name, ())
        X = sp.diag(*[S0.x[s] for s in S0.species])
        G = S0.L * X * S0.kernel()
        drop_r = [S0.free_enz.index(e) for e in cl]
        keep_r = [i for i in range(S0.k) if i not in drop_r]
        Gc = G.extract(keep_r, keep_r)
        Xc = {M.x[s]: S0.x[s] for s in M.species}
        check(sp.expand(Gc.det(method='berkowitz') - M.kernel_det().xreplace(Xc)) == 0,
              f'{key}: clamped = standalone with the law row and kernel column of {cl} deleted')
    n_coef += len(co); n_vert += len(V)
    led.append(dict(id=f'MOD-{key}', status='INDEPENDENT_CERTIFICATE_VERIFIED',
                    what=f'{key}: (I) at loading <= 1/{W}: {len(co)} coefficients of the {M.k} x {M.k} kernel determinant, '
                         f'multi-affine, >= 0 at all {len(V)} vertices'))
    print(f'{key:16s} k={M.k} {len(co):4d} coefficients {len(V):5d} vertices  min >= 0  ({time.time() - t0:.1f}s)', flush=True)

for m in (1, 2):
    realizability_checks(m)
for name in ('conv1', 'convdual'):
    MA, MB = Module(name, ('Ka',)), Module(name, ('Kb',))
    check(relabel_image(MA, kernel_polynomial(MA, 1), MB, kernel_polynomial(MB, 1), dict(Ka='Kb', Kb='Ka')),
          f'{name}: mode Kb is the image of mode Ka')
led += [
    dict(id='MOD-KERNEL', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
         what='laws, rank, kernel basis and kappa = (-1)^r prod sigma prod D for all 18 module modes (exact symbolic)'),
    dict(id='MOD-POLYTOPE', status='ANALYTIC_PROOF',
         what='realizable (v, alpha) = product of open intervals/hexagons and (0,1)^routes; closure vertices realized exactly'),
    dict(id='MOD-AFFINE', status='ANALYTIC_PROOF',
         what='one rank-one kernel update per step (checked): coefficients affine per step and per alpha, so minima at vertices'),
    dict(id='MOD-CLAMP', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
         what='clamped mode = standalone kernel matrix with the clamped law row and kernel column deleted (D_c of Lemma 8)'),
    dict(id='MOD-W', status='ANALYTIC_PROOF',
         what='(I) at W0 implies (I) at every W >= W0: F_W(u, x) = F_W0(u + (W - W0) sum C, x)'),
]
if ONLY:
    print(f'PARTIAL CHECK PASSED for {keys} (not a verification: no ledger written)')
    sys.exit(0)
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_modules.json'), 'w'), indent=1)
print(f'VERIFIED: {len(keys)} module modes, {n_coef} coefficients, {n_vert} vertex evaluations per coefficient set '
      f'({time.time() - t_all:.0f}s)')
