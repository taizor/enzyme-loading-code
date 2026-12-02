"""Independent verifier (v2.7, Phase C1): root polytope, domain lemma, MAPK composition and unsafe side, tier transfer.

Sections (all from definitions in the paper or the notes; nothing under code/ is read):
  POLY  the root polytope lemma (notes/ROOT_POLYTOPE_LEMMA.md): exact vertex enumeration of P_m, m = 2..5, and of all
        sign-restricted polytopes for m = 2..4; exact transport decompositions.
  DOM   the domain lemma (notes/DOMAIN_LEMMA.md): every step as a symbolic identity; the identities Bj1x = beta_{j+1},
        BL1x = beta_{L-1}, B0x = beta_0 as polynomial identities for T = 4..9 (regression); W_i + 1 > beta_i through
        Q_i(beta_i) < 0, and the domain bounds below the root, at 600 random sizes per domain (regression).
  MAPK  Corollary 26: the cascade KKK -> (KK -> K with a shared phosphatase) satisfies the hypotheses of Theorem 12 (the
        only shared species of the parts is the input kinase KKKp; the pair module is the certified sharedPdd up to
        names, standalone and with KKKp clamped); the Lemma 8 identity holds exactly; the leading coefficient of
        (-1)^r e_r prod x along the archive's one-parameter family is (W - 7)/2 exactly.
  XFER  the exterior transfer (notes/EXTERIOR_TRANSFER_THEOREM.md): the ring coordinates are unimodular and local for
        T = 2..6; the transfer reproduces det(L X R~) exactly (symbolic for T = 2, 3; at vertex and integer parameter
        points with integer concentrations for T = 4..6) - a regression of the general theorem.
Writes review/out/ledger_phaseC.json. (--only SECTION,SECTION for the negative tests: no ledger is written.)
"""
import itertools, json, os, random, sys, time
from fractions import Fraction
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check

ONLY = sys.argv[sys.argv.index('--only') + 1].split(',') if '--only' in sys.argv else None
SECTIONS = ['POLY', 'DOM', 'MAPK', 'XFER']
led = []
t00 = time.time()


def run(sec):
    return ONLY is None or sec in ONLY


# ---------------------------------------------------------------- POLY
if run('POLY'):
    from rootpoly import vertices, roots, restricted_roots, inside, transport, zero_is_vertex
    for m in range(2, 6):
        V = vertices(m)
        check(V == roots(m) and len(V) == m * (m - 1), f'P_{m}: vertices are the m(m-1) roots')
    n = 0
    for m in (2, 3, 4):
        for sg in itertools.product((-1, 0, 1), repeat=m):
            if not any(sg):
                continue
            V, G = vertices(m, sg), restricted_roots(m, sg)
            check(V <= G and all(inside(g, sg) for g in G), f'restricted P_{m} {sg}: hull of 0 and the allowed roots')
            z = tuple(Fraction(0) for _ in range(m))
            check((z in V) == zero_is_vertex(sg), f'restricted P_{m} {sg}: 0 is a vertex iff <= 1 route is unrestricted')
            check(V == (G if zero_is_vertex(sg) else G - {z}), f'restricted P_{m} {sg}: vertices = generators (0 iff test)')
            n += 1
    # permanent regression (G0-2, v2.8): m = 2 with one side restricted; 0 is a vertex although a route is unrestricted
    for sg in ((1, 0), (0, 1), (-1, 0), (0, -1)):
        V = vertices(2, sg)
        check(len(V) == 2 and tuple(Fraction(0) for _ in range(2)) in V, f'm = 2, signs {sg}: segment with vertex 0')
    check(tuple(Fraction(0) for _ in range(3)) not in vertices(3, (1, 0, 0)), 'm = 3, two unrestricted routes: 0 not a vertex')
    rnd = random.Random(7)
    for _ in range(200):
        m = rnd.randint(2, 6)
        q = [Fraction(rnd.randint(-9, 9), 10) for _ in range(m - 1)]
        q.append(-sum(q))
        if sum(abs(z) for z in q) > 2:
            continue
        pi, s = transport(q)
        check(all(p >= 0 for p in pi.values()) and sum(pi.values()) == s <= 1, 'transport plan')
        check([sum(p * ((k == i) - (k == j)) for (i, j), p in pi.items()) for k in range(m)] == q, 'decomposition')
    led += [dict(id='POLY-LEMMA', status='ANALYTIC_PROOF', what='root polytope lemma: closure of the step region = conv{e_i - e_j}'),
            dict(id='POLY-CHECK', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                 what=f'vertices of P_2..P_5 (2, 6, 12, 20) and {n} sign-restricted polytopes, exact')]
    print(f'POLY  root polytopes m = 2..5, {n} sign patterns, transport decompositions ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- DOM
if run('DOM'):
    from domains import rule, bound_Bj1x, bound_BL1x, bound_B0x, Xhat, d_seq, pr
    n_, c, X, Z, d, Pi, M, S, E, O, o = sp.symbols('n c X Z d Pi M S E O o')
    for oo in (0, 1):
        # d_{k+1} = (n+1) d + (-1)^k with d = X - Pi + o, o = [k odd]; X_{k+1} = (n+1) X + o n, Pi_{k+1} = (n+1) Pi
        lhs = (n_ + 1) * (X - Pi + oo) + (1 - 2 * oo)
        rhs = ((n_ + 1) * X + oo * n_) - (n_ + 1) * Pi + (1 - oo)
        check(sp.expand(lhs - rhs) == 0, 'step 3: d = X^ - Pi + [k odd]')
        # bracket with X = d + Pi - [k odd], Z = 2 Pi - 1 - X, subtracted c [k even]
        Xv = d + Pi - oo
        br = Xv * (c + 1) + (2 * Pi - 1 - Xv) + c + 1 - c * (1 - oo)
        check(sp.expand(br - (Pi * (c + 2) + c * d)) == 0, 'step 4: bracket')
        # X + Z = 2 Pi - 1 propagates
        check(sp.expand(((n_ + 1) * X + oo * n_ + (n_ + 1) * Z + (1 - oo) * n_) - ((n_ + 1) * (X + Z) + n_)) == 0, 'step 1')
    check(sp.expand((n_ + 1) * (2 * Pi - 1) + n_ - (2 * (n_ + 1) * Pi - 1)) == 0, 'step 1: X + Z = 2 Pi - 1')
    check(sp.expand(n_ * M - ((n_ + 1) * M - M)) == 0, 'step 1: telescoping n_u M_u = M_{u-1} - M_u')
    check(sp.expand((Pi - d) * M * (c + 2) + 2 * d * M * (c + 1) - M * (Pi * (c + 2) + c * d)) == 0, 'step 4: beta leading part')
    beta = n_ * M * (Pi * (c + 2) + c * d) + S
    delta = (2 * n_ * Pi + 1) * M - 1
    check(sp.expand(beta - delta - (n_ * M * c * (Pi + d) + S - M + 1)) == 0, 'step 6: beta - delta')
    x = sp.Symbol('x')
    check(sp.expand((x ** 2 - beta * x + delta - beta).subs(x, beta) - (delta - beta)) == 0, 'step 6: Q at beta')
    for jo in (0, 1):
        for To in (0, 1):                  # j mod 2, T mod 2; k = j + 1; class of k is weighted c + 1 iff k = L - 1 mod 2
            k_is = ((jo + 1) - (To - 2)) % 2 == 0
            Sk = (c + 1) * E + O if k_is else E + (c + 1) * O        # E: u = k (mod 2), O: the other class
            sfx = (c + 1) * O + E if (jo == 0) != (To == 1) else O + (c + 1) * E
            check(sp.expand(Sk - sfx) == 0, f'step 5: suffix (j odd {jo}, T odd {To})')
    nid = 0
    for T in range(4, 10):
        n = list(sp.symbols(f'n0:{T}')); L = T - 1; Rf = rule(n)
        for j in range(1, L - 1):
            check(sp.expand(bound_Bj1x(n, j) - Rf[j + 1][0]) == 0, f'Bj1x = beta_(j+1), T = {T}, j = {j}'); nid += 1
            check(sp.expand(bound_B0x(n, j) - Rf[0][0]) == 0, f'B0x = beta_0, T = {T}, j = {j}'); nid += 1
        for j in range(1, L - 2):
            b, Xl = bound_BL1x(n, j)
            check(sp.expand(b - Rf[L - 1][0]) == 0 and sp.expand(Xl - Xhat(n, L - 1)) == 0, f'BL1x = beta_(L-1), T = {T}, j = {j}'); nid += 1
        for i, (be, de) in enumerate(Rf):
            dd = d_seq(n, i)
            Sv = be - n[i] * pr(n, i + 1, L - 1) * (pr(n, 0, i - 1) * (n[L] + 2) + dd * n[L])
            check(sp.expand(be - de - (n[i] * pr(n, i + 1, L - 1) * n[L] * (pr(n, 0, i - 1) + dd) + Sv - pr(n, i + 1, L - 1) + 1)) == 0,
                  f'beta - delta identity, T = {T}, i = {i}')
    rnd = random.Random(2)
    cnt = {'Bj1x': 0, 'BL1x': 0, 'B0x': 0}
    for name in cnt:
        for _ in range(600):
            T = rnd.randint(6, 10); L = T - 1; j = rnd.randint(1, L - 3)
            ns = [rnd.choice([1, 1, 2, 3, 5, 9, 30, 100]) for _ in range(T)]
            Rf = rule(ns)
            i, B = {'Bj1x': (j + 1, bound_Bj1x(ns, j)), 'BL1x': (L - 1, bound_BL1x(ns, j)[0]), 'B0x': (0, bound_B0x(ns, j))}[name]
            be, de = Rf[i]
            check(B == be, f'{name} = beta at a random size')
            check(be * be - be * be + de - be < 0, f'{name}: Q(beta) < 0, so W_i + 1 > beta')
            check(abs(d_seq(ns, i)) <= pr(ns, 0, i - 1) - 1, '|d_i| <= Pi_i - 1')
            cnt[name] += 1
    led += [dict(id='DOM-LEMMA', status='ANALYTIC_PROOF',
                 what='domain lemma: Bj1x, BL1x (and B0x) equal beta of the rule forms of Theorem 25, and W_i + 1 > beta_i, for all sizes'),
            dict(id='DOM-STEPS', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                 what=f'each step of the proof as a symbolic identity (both parities); {nid} identities for T = 4..9 (regression); '
                      f'600 random sizes per domain (regression)')]
    print(f'DOM   steps checked; {nid} polynomial identities T = 4..9; random sizes {cnt} ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- MAPK
if run('MAPK'):
    from mapkcomp import nets, leading_coefficient, PAIR, UP
    from compose import ring, names_of, F_flint, Net
    from shared import MOTIFS
    N, U, D, Dc = nets()
    ctx = ring(names_of(N) + ['W'])
    shared_species = set(U.species) & set(D.species)
    check(shared_species == {'KKKp'}, f'the parts share only the input kinase KKKp: {shared_species}')
    check({e for e, _, _ in UP}.isdisjoint({e for e, _, _ in PAIR}), 'no enzyme acts in both parts')
    FU = F_flint(U, ctx)
    check(F_flint(N, ctx) == F_flint(Dc, ctx) * FU.subs({'x_KKKp': 0}) + F_flint(D, ctx) * FU.derivative('x_KKKp'),
          'Lemma 8 identity for the cascade')
    ren = {'E1': 'KKKp', 'A': 'KK', 'Ap': 'KKp', 'App': 'KKpp', 'B': 'K', 'Bp': 'Kp', 'Bpp': 'Kpp', 'P': 'P'}
    rmap = lambda r: tuple(ren[z] for z in r)
    m = MOTIFS['sharedPdd']
    check(sorted(map(rmap, m['routes'])) == sorted(PAIR), 'the pair module is sharedPdd up to names')
    led.append(dict(id='MAPK-T12', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                    what='Corollary 26 safe side by Theorem 12: forest of the KKK single cycle and the pair module (sharedPdd up to '
                         'names) attached only through KKKp; Lemma 8 identity exact; certificates: SH-sharedPdd/none, SH-sharedPdd/E1 '
                         '(W = 7), MOD-1site (W = 1, hence 7)'))
    e, lead = leading_coefficient(N, ctx, F_flint(N, ctx))
    check(lead == {0: Fraction(-7, 2), 1: Fraction(1, 2)}, f'leading coefficient {lead} is (W - 7)/2')
    led.append(dict(id='MAPK-UNSAFE', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                    what='unsafe side of Corollary 26: along the one-parameter steady-state family (net flux 1 on every reaction, '
                         'loadings < 1/W), the leading coefficient of prod sigma prod D * F is (W - 7)/2 exactly'))
    print(f'MAPK  Theorem 12 hypotheses, Lemma 8 identity, leading coefficient (W - 7)/2 ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- XFER
if run('XFER'):
    from transfer import theorem25, ring_rows, transfer_F, direct_F, states
    from compose import ring, names_of
    check(len(states()) == 20 and sorted(len(a) for a, b in states()) == [0] + [1] * 9 + [2] * 9 + [3], '20 states')
    sizes = [(1, 1), (2, 1), (1, 2), (2, 2), (1, 1, 1), (2, 1, 1), (1, 1, 1, 1), (2, 1, 1, 1), (1, 1, 2, 1), (1, 1, 1, 1, 1),
             (1, 2, 1, 1, 1), (1, 1, 1, 1, 1, 1)]
    for ns in sizes:
        net = theorem25(list(ns))
        ring_rows(net, list(ns))                    # unimodular change of basis and locality (checked inside)
    nsym = 0
    for ns, sub in [((1, 1), False), ((1, 1), True), ((2, 1), False), ((1, 2), False), ((2, 2), True), ((1, 1, 1), False),
                    ((1, 1, 1), True), ((2, 1, 1), False)]:
        net = theorem25(list(ns)); ctx = ring(names_of(net) + ['W'])
        a, eps = direct_F(net, list(ns), ctx, sub); b, _ = transfer_F(net, list(ns), ctx, sub)
        check(a == b and eps in (1, -1), f'transfer = determinant, {ns}, substituted {sub}'); nsym += 1
    rnd = random.Random(5); npt = 0
    for ns in [(1, 1, 1, 1), (2, 1, 1, 1), (1, 1, 2, 1), (1, 1, 1, 1, 1), (1, 2, 1, 1, 1), (1, 1, 1, 1, 1, 1)]:
        net = theorem25(list(ns)); ctx = ring(names_of(net) + ['W'])
        for kind in ('zero', 'fwd', 'rev', 'mixed', 'int'):
            pr_ = {net.al[c]: (rnd.randint(-3, 3) if kind == 'int' else rnd.choice([0, 1])) for c in net.cpl}
            pr_.update({net.v[c]: {'zero': 0, 'fwd': 1, 'rev': -1, 'mixed': rnd.choice([-1, 0, 1]),
                                   'int': rnd.randint(-3, 3)}[kind] for c in net.v})
            xv = {n: rnd.randint(1, 9) for n in ctx.names()}
            a, _ = direct_F(net, list(ns), ctx, True, pr_, xv); b, _ = transfer_F(net, list(ns), ctx, True, pr_, xv)
            check(a == b, f'transfer = determinant at a point, {ns} {kind}'); npt += 1
    led += [dict(id='XFER-THEOREM', status='ANALYTIC_PROOF',
                 what='exterior transfer theorem: det(L X R~) of Theorem 25 networks = product of tier operators on the 20-state space'),
            dict(id='XFER-REGR', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                 what=f'regression: ring coordinates unimodular and local for {len(sizes)} sizes (T = 2..6); transfer = determinant '
                      f'symbolically ({nsym} cases, T = 2, 3) and at {npt} parameter/concentration points (T = 4..6)')]
    print(f'XFER  ring coordinates for {len(sizes)} sizes; {nsym} symbolic and {npt} point regressions ({time.time() - t00:.0f}s)', flush=True)

if ONLY:
    print(f'PARTIAL CHECK PASSED for {ONLY} (not a verification: no ledger written)')
    sys.exit(0)
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_phaseC.json'), 'w'), indent=1)
print(f'VERIFIED: root polytope, domain lemma, Corollary 26 composition and unsafe side, tier transfer ({time.time() - t00:.0f}s)')
