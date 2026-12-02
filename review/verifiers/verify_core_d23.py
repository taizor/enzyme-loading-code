"""Independent verifier for P143 / Proposition S121: (C2) and (C3) for the kind-(d) core tails with one of the four letters
on tier j + 1 and an alternating word of at least two tiers above it (v2.9).

    python3 review/verifiers/verify_core_d23.py [--workers 2] [--only SETUP | gen | j1n1 | j1n2]

Reads research/TIER_LETTER_DATABASE.json (certified by verify_letter_algebra.py), certificates/generator_cones.json
(certified by verify_generator_cones.py), certificates/core_d23.json, lib/core_d.py, lib/c23.py, lib/bilinear.py,
lib/letters.py, lib/exact.py; nothing under code/, no pickles, no floating point.

SETUP (exact, symbolic in n, W):
  * Lemma S61 / S62 for all single-variable middle letters (Theorem S53 convention): U -> U = [[1, a, b], [0, g, 0], [0, 0, g]];
    KU -> KU = PU -> PU = [[1, 0, b], [0, 1, -a], [0, 0, g]]; C0: KP -> KP = [[-1, 0, -b], [0, -1, a], [0, 0, W - g]];
    C1: PU -> KP = -(PU -> PU) + W E(pt, kp); FC: KU -> KP = (KU -> KU) + W E(kt, kp); no other level-2 entries;
  * the four letters X:10/01, X:10/00, C1:10/00, FC:10/01 have g = -n, and A = C0:10/00, B = C0:10/01 have g = -(n + 1);
  * composition of similarities (Lemma S93): D(g1, v1) D(g2, v2) = D(g1 g2, v2 + g2 v1);
  * Lemma S108 for alternating words of 2, 3 and 4 tiers (both phases): G = sigma P, V = (sigma p, -sigma q) up to the order,
    p + q = P - 1, p >= P n_1/(n_1 + 1), q >= P n_2/((n_1 + 1)(n_2 + 1)) (coefficient tests); for longer words the
    recursion of its proof;
  * every kind-(d) generator equals the actual level-2 block of its letter applied to (D_{G,V} of the dead part,
    rho c_kp (zeta, 1)) - the formula of Lemma S99 (d) with D_1 = identity;
  * the tails: 12,960 nonzero, 3,384 distinct K rows and 3,384 distinct P rows; every row is affine in (G, V) and
    bilinear in (theta, rho); the P rows are exactly the mirror images (Lemma S72: V1 <-> V2, (p, q1, q2) -> (p, q2, q1))
    of the K rows, and the eight similarities are closed under V1 <-> V2, so (C3) on the P rows is (C2) on the K rows;
  * region facts (coefficients >= 0): Dn - 1, RBm - Dn, phi - plo, plo, P'' - 1 - phi, so 1 <= Dn <= RBm and the
    similarity segment is nonempty.
gen, j1n1, j1n2: for each region, the certificate's row digest equals the rows built here, every one of the 3,384 x 32
cases is listed exactly once (lower bound 0 unless listed), no failure is listed, and each case passes the bilinear-strip
test (lib/bilinear.py) with the listed lower bound for rho, by nonnegative coefficients.
Premises taken from the paper (hand proofs): Lemma S78 and the box constants of the proof of Proposition S109 (the three
regions and their test polynomials), Lemma S99 items 1 to 3 (the KP box and rho >= the product bound), Lemma S108 for every
length, Lemma S126 (alternating words are the core). Writes review/out/ledger_core_d23.json when all sections run.
"""
import hashlib, itertools, json, os, sys, time
from multiprocessing import Pool
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import core_d as K
import c23

ARGS = sys.argv[1:]
WORKERS = int(ARGS[ARGS.index('--workers') + 1]) if '--workers' in ARGS else 2
ONLY = ARGS[ARGS.index('--only') + 1].split(',') if '--only' in ARGS else None
ROWS = tuple(map(int, ARGS[ARGS.index('--rows') + 1].split(':'))) if '--rows' in ARGS else None   # partial runs (negative tests)
if ROWS and ONLY is None:
    sys.exit('--rows needs --only')
run = lambda s: ONLY is None or s in ONLY
t00 = time.time()
n, W = K.n, K.W
db = K.load_db()
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
led = []
S, R, Cl, Gs, tl = K.tails(db, gc['types']['mid']['generators'], gc['types']['last']['generators'])
Kr, Pr = K.row_sets(tl)
digest = hashlib.sha256('\n'.join('|'.join(str(x) for x in r) for r in Kr).encode()).hexdigest()
L2 = K.L2

if run('SETUP'):
    z = sp.zeros(3, 3)
    for nm, (g, a_, b_, M1, M2, rid) in S.items():
        U = M1[0:3, 0:3]
        check(U == sp.Matrix([[1, a_, b_], [0, g, 0], [0, 0, g]]), f'Lemma S61 U block of {nm}')
        D_ = sp.Matrix([[1, 0, b_], [0, 1, -a_], [0, 0, g]])
        blk = lambda i, k: M2[3 * i:3 * i + 3, 3 * k:3 * k + 3]
        check(blk(0, 0) == D_ and blk(1, 1) == D_ and blk(0, 1) == z and blk(1, 0) == z, f'Lemma S62 KU, PU blocks of {nm}')
        kind = nm.split(':')[0]
        Ekp = lambda col: sp.Matrix(3, 3, lambda i, k: W if (i, k) == (col, 2) else 0)
        want = {'C0': (z, z, sp.Matrix([[-1, 0, -b_], [0, -1, a_], [0, 0, W - g]])),
                'C1': (z, -D_ + Ekp(1), z), 'FC': (D_ + Ekp(0), z, z)}.get(kind, (z, z, z))
        check((blk(0, 2), blk(1, 2), blk(2, 2)) == want and blk(2, 0) == z and blk(2, 1) == z, f'Lemma S62 KP blocks of {nm}')
    for nm in K.FOUR:
        check(sp.expand(S[nm][0] + n) == 0, f'{nm}: g = -n')
    check([tuple(S[x][:3]) for x in K.FOUR] == [(-n, -n, 0), (-n, 0, -n), (-n, 1, -n), (-n, -n, 1)],
          'the four letters: g = -n and an offset coordinate -n')
    check(sorted(x for x, v in S.items() if x[:2] != 'C0' and sp.expand(v[0] + n) == 0 and -n in (v[1], v[2])) == sorted(K.FOUR),
          'the four letters are exactly the non-C0 letters with g = -n and an offset -n')
    check([tuple(S[x][:3]) for x in K.ALT] == [(-n - 1, 0, -n), (-n - 1, -n, 0)], 'the carriers A, B')
    g1, g2, a1, b1, a2, b2, x0, x1, x2 = sp.symbols('g1 g2 a1 b1 a2 b2 x0 x1 x2')
    lhs = K.Dmap(g1, a1, b1, K.Dmap(g2, a2, b2, [x0, x1, x2]))
    check([sp.expand(u - v) for u, v in zip(lhs, K.Dmap(g1 * g2, a2 + g2 * a1, b2 + g2 * b1, [x0, x1, x2]))] == [0, 0, 0], 'Lemma S93 composition')
    # Lemma S108 for k = 2, 3, 4 (letters in order from the lowest tier; the word acts as D(lowest) ... D(highest))
    for k in (2, 3, 4):
        N = sp.symbols(f'u0:{k}')                        # n_t = 1 + u_t
        ns = [1 + u for u in N]
        for phase in (0, 1):
            Gw, V = sp.Integer(1), [sp.Integer(0), sp.Integer(0)]
            for t in reversed(range(k)):                 # compose from the highest tier down: V = sum v_t prod_{s>t} g_s
                gt = -(ns[t] + 1); vt = [0, -ns[t]] if (t + phase) % 2 == 0 else [-ns[t], 0]
                V = [sp.expand(vt[0] * Gw + V[0]), sp.expand(vt[1] * Gw + V[1])]; Gw = sp.expand(Gw * gt)
            P_ = sp.expand(sp.Mul(*[x + 1 for x in ns])); sg = (-1) ** k
            check(sp.expand(Gw - sg * P_) == 0, f'S108: G = sigma P, k = {k}')
            first = 1 if phase == 0 else 0                # coordinate that receives the offset of the lowest tier
            p_, q_ = sp.expand(sg * V[first]), sp.expand(-sg * V[1 - first])
            check(sp.expand(p_ + q_ - P_ + 1) == 0, f'S108: p + q = P - 1, k = {k}')
            plo = sp.expand(sp.cancel(P_ * ns[0] / (ns[0] + 1))); qlo = sp.expand(sp.cancel(P_ * ns[1] / ((ns[0] + 1) * (ns[1] + 1))))
            for e in (p_ - plo, q_ - qlo):
                check(all(cc >= 0 for cc in sp.Poly(sp.expand(e), *N).coeffs()), f'S108: bounds, k = {k}')
    # the generator formula against the actual letter blocks
    for (lab, g) in Gs:
        ci, nm = lab[0], lab[1]
        cv = [sp.sympify(e).subs(n, K.c) for e in dict(Cl)[ci]]
        v = K.dead(cv, K.G, K.V1, K.V2)
        if len(lab) == 4:
            r0 = K.R1 * cv[8]
            v[6:9] = [r0 * lab[2] * K.T1, r0 * lab[3] * K.T1, r0]
        M2 = S[nm][4].subs({n: K.m})
        w_ = (M2 * sp.Matrix(v)).applyfunc(sp.expand)
        check(list(w_) == g, f'generator {lab}: Lemma S99 (d) formula = letter block applied')
    check((len(tl), len(Kr), len(Pr)) == (12960, 3384, 3384), 'tail and row counts')
    check(sorted(tuple(str(x) for x in K.mirror_row(p)) for p in Pr) == sorted(tuple(str(x) for x in r) for r in Kr),
          'Lemma S72: the P rows are the mirror images of the K rows')
    for mode in ('gen', 'j1n1', 'j1n2'):
        Dm = K.domain(mode)
        sims = {tuple(str(x) for x in s) for s in Dm['sims']}
        check(sims == {(s[0], s[2], s[1]) for s in sims}, f'{mode}: similarities closed under V1 <-> V2')
        for nm_, f in Dm['lowfacts'].items():
            check(f.is_zero() or min(f.coeffs()) >= 0, f'{mode}: region fact {nm_} >= 0')
    led.append(dict(id='P143-SETUP', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                    what='Lemmas S61, S62, S93 on the letters; S108 for k = 2..4; kind-(d) generators = letter blocks; '
                         '12,960 tails, 3,384 K and 3,384 P rows; P = mirror(K); region facts'))
    print(f'SETUP passed ({time.time() - t00:.0f}s)', flush=True)

_ROWS = None


def _init(rows_ser):
    global _ROWS
    C = K.ctx9()
    _ROWS = [tuple(C.from_dict({tuple(k): v for k, v in x}) for x in r) for r in rows_ser]


_T = {}


def _work(job):
    mode, i0, i1, only = job
    if mode not in _T:
        _T[mode] = c23.Tester(mode)
    bad = []
    for i in range(i0, i1):
        res = _T[mode].row(_ROWS[i], only=only[i - i0])
        bad += [(i, k) for k, v in res.items() if v < 0 or v != only[i - i0][k]]
    return bad


modes = [m for m in ('gen', 'j1n1', 'j1n2') if run(m)]
if modes:
    cert = json.load(open(os.path.join(R_, 'certificates', 'core_d23.json')))
    check(cert.get('row_digest') == digest and cert.get('rows') == len(Kr), 'certificate rows = the rows built here')
    rows_ser = [tuple(tuple((tuple(k), v) for k, v in x.to_dict().items()) for x in r) for r in Kr]
    cases = [(si, s1, s2) for si in range(8) for s1 in (1, -1) for s2 in (1, -1)]
    with Pool(WORKERS, initializer=_init, initargs=(rows_ser,)) as pool:
        for mode in modes:
            d = cert['domains'][mode]
            check(d['failures'] == [] and d['cases'] == 32 * len(Kr), f'{mode}: complete, no failure')
            exc = d['nonzero_lower_bounds']
            for k_, v in exc.items():
                i, si, s1, s2 = map(int, k_.split(':'))
                check(0 <= i < len(Kr) and 0 <= si < 8 and s1 in (1, -1) and s2 in (1, -1) and v in (1, 2, 3), f'{mode}: case {k_}')
            only = [{c_: exc.get(f'{i}:{c_[0]}:{c_[1]}:{c_[2]}', 0) for c_ in cases} for i in range(len(Kr))]
            B = 48
            lo_, hi_ = ROWS or (0, len(Kr))
            jobs = [(mode, i, min(i + B, hi_), only[i:i + B]) for i in range(lo_, hi_, B)]
            t1 = time.time(); bad = []
            for b in pool.imap_unordered(_work, jobs):
                bad += b
            check(not bad, f'{mode}: failing cases {bad[:5]}')
            led.append(dict(id=f'P143-{mode}', status='INDEPENDENT_CERTIFICATE_VERIFIED',
                            what=f'(C2) on {len(Kr)} K rows x 32 cases = {32 * len(Kr)} cases, exact, region {mode}; (C3) by the mirror'))
            print(f'{mode}: {32 * (hi_ - lo_)} cases verified ({time.time() - t1:.0f}s)', flush=True)

if ONLY is None:
    os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
    json.dump(led, open(os.path.join(R_, 'out', 'ledger_core_d23.json'), 'w'), indent=1)
    print(f'VERIFIED ({time.time() - t00:.0f}s)')
else:
    print(f'PARTIAL CHECK PASSED for {ONLY} (not a verification: no ledger written)')
