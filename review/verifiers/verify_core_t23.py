"""Independent verifier for P145_c2 / Proposition S123 (C2) and (C3): the kind-(d) tails whose letter on tier L - 1 is one
of the twelve letters with g = +-n, below it the alternating word S1 on tiers j + 1..L - 2 (at least three tiers) (v2.11).

    python3 review/verifiers/verify_core_t23.py [--workers 2] [--only SETUP | gen | j1n1 | j1n2] [--rows a:b]

Reads research/TIER_LETTER_DATABASE.json (verify_letter_algebra.py), certificates/generator_cones.json
(verify_generator_cones.py), lib/core_d.py, lib/core_t.py, lib/c23.py, lib/c23t.py, lib/letters.py, lib/exact.py; nothing under code/, no pickles, no
floating point, no certificate (theta_{L-1} is exact and there is no rho, so there is no choice to certify: every case is
recomputed).

SETUP (exact, symbolic in n, m, W):
  * the twelve letters are the off-diagonal X, C1, FC letters with g != 0 (g = +-n); the six left out have g = 0;
  * every top generator equals D_{S1} applied to the actual level-2 block of its letter (size m) on the dead column with
    KP part r0 (zeta, 1), zeta = (+-T1, +-T1): Lemma S99 (d) with the letter on tier L - 1 (the formula of
    lib/core_t.generators_t against the letter blocks of the database);
  * the tails: 12,096 distinct K rows and 12,096 distinct P rows; every row is affine in (G, V) and free of rho; the P rows
    are exactly the mirror images (Lemma S72) of the K rows, and the eight similarities of each region are closed under
    V1 <-> V2, so (C3) on the P rows is (C2) on the K rows (this exchange is the only symmetry used, once);
  * region facts (coefficients >= 0): hd - 1 = W - n_L >= 0 (so theta_{L-1} = hn/hd is defined), phi - plo, plo,
    P1 - 1 - phi (the similarity segment of Lemma S108 for S1 is nonempty).
gen, j1n1, j1n2: each of the 12,096 x 32 cases (8 similarities x 4 signs) passes hd A + hn B >= 0 by nonnegative
coefficients (theta_{L-1} = hn/hd exactly; a row depending on rho is an error).
Premises taken from the paper (hand proofs): Lemma S78 and the box constants of Proposition S109 (the three regions and
their test polynomials), theta_{L-1} = (n_L + 1)/(W - n_L + 1) (Proposition S123), Lemma S108 for every length
(notes/SIMILARITY_LEMMA.md, verify_premises.py), Lemma S126. Writes review/out/ledger_core_t23.json when all sections run.
"""
import hashlib, itertools, json, os, sys, time
from multiprocessing import Pool
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import core_d as K
import core_t
import c23t

ARGS = sys.argv[1:]
WORKERS = int(ARGS[ARGS.index('--workers') + 1]) if '--workers' in ARGS else 2
ONLY = ARGS[ARGS.index('--only') + 1].split(',') if '--only' in ARGS else None
ROWS = tuple(map(int, ARGS[ARGS.index('--rows') + 1].split(':'))) if '--rows' in ARGS else None
if ROWS and ONLY is None:
    sys.exit('--rows needs --only')
run = lambda s: ONLY is None or s in ONLY
t00 = time.time()
n, W = K.n, K.W
db = K.load_db()
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
led = []
S, R, Cl, Gs, tl = core_t.tails_t(db, gc['types']['mid']['generators'], gc['types']['last']['generators'])
Kr, Pr = K.row_sets(tl)
digest = hashlib.sha256('\n'.join('|'.join(str(x) for x in r) for r in Kr).encode()).hexdigest()
print(f'{len(tl)} tails, {len(Kr)} K rows, {len(Pr)} P rows, digest {digest[:16]} ({time.time() - t00:.0f}s)', flush=True)

if run('SETUP'):
    tw = core_t.twelve(S)
    offd = sorted(x for x in S if x[:2] in ('X:', 'C1', 'FC') and x.split(':')[1][:2] != x.split(':')[1][3:])
    check(len(offd) == 18 and len(tw) == 12 and set(tw) <= set(offd) and all(sp.expand(S[x][0] ** 2 - n ** 2) == 0 for x in tw),
          'twelve letters: off-diagonal X, C1, FC letters with g = +-n')
    check(sorted(set(offd) - set(tw)) == sorted(core_t.G0_LETTERS) and all(sp.expand(S[x][0]) == 0 for x in core_t.G0_LETTERS),
          'the six off-diagonal X, C1, FC letters left out have g = 0')
    for (lab, g) in Gs:
        ci, nm = lab[0], lab[1]
        cv = [sp.sympify(e).subs(n, K.c) for e in dict(Cl)[ci]]
        v = list(cv)
        r0 = cv[8]
        z1, z2 = (lab[2][0] * K.T1, lab[2][1] * K.T1) if len(lab) == 3 else (0, 0)
        v[6:9] = [r0 * z1, r0 * z2, r0]
        M2 = S[nm][4].subs({n: K.m})
        w_ = list((M2 * sp.Matrix(v)).applyfunc(sp.expand))
        check(all(e == 0 for e in w_[6:9]), f'generator {lab}: no KP part after a non-C0 letter (Lemma S62)')
        check([sp.expand(x) for x in K.dead(w_, K.G, K.V1, K.V2)] == g, f'generator {lab}: Lemma S99 (d) formula = D_S1 (letter block applied)')
        check((len(lab) == 3) == (nm[:2] in ('FC', 'C1')), f'generator {lab}: zeta corners exactly for FC and C1')
    check((len(Kr), len(Pr)) == (12096, 12096), 'K and P row counts')
    check(sorted(tuple(str(x) for x in K.mirror_row(p)) for p in Pr) == sorted(tuple(str(x) for x in r) for r in Kr),
          'Lemma S72: the P rows are the mirror images of the K rows')
    for mode in ('gen', 'j1n1', 'j1n2'):
        Dm = core_t.domain_top(mode)
        check(Dm['exact'] is True and 'lows' not in Dm, f'{mode}: exact theta, no rho bound')
        sims = {tuple(str(x) for x in s) for s in Dm['sims']}
        check(len(sims) == 8 and sims == {(s[0], s[2], s[1]) for s in sims}, f'{mode}: 8 similarities closed under V1 <-> V2')
        for nm_, f in Dm['lowfacts'].items():
            check(f.is_zero() or min(f.coeffs()) >= 0, f'{mode}: region fact {nm_} >= 0')
    led.append(dict(id='P145c2-SETUP', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                    what=f'twelve letters; {len(Gs)} top generators = letter blocks + D_S1; 12,096 K and 12,096 P rows; P = mirror(K); region facts'))
    print(f'SETUP passed ({time.time() - t00:.0f}s)', flush=True)

_ROWS = None
_T = {}


def _init(rows_ser):
    global _ROWS
    C = K.ctx9()
    _ROWS = [tuple(C.from_dict({tuple(k): v for k, v in x}) for x in r) for r in rows_ser]


def _work(job):
    mode, i0, i1 = job
    if mode not in _T:
        _T[mode] = c23t.TesterTop(mode)
    bad = []
    for i in range(i0, i1):
        res = _T[mode].row(_ROWS[i])
        check(len(res) == 32, 'eight similarities x four signs')
        bad += [(i, k) for k, v in res.items() if v != 0]
    return bad


modes = [m for m in ('gen', 'j1n1', 'j1n2') if run(m)]
if modes:
    rows_ser = [tuple(tuple((tuple(k), v) for k, v in x.to_dict().items()) for x in r) for r in Kr]
    with Pool(WORKERS, initializer=_init, initargs=(rows_ser,)) as pool:
        for mode in modes:
            B = 48
            lo_, hi_ = ROWS or (0, len(Kr))
            jobs = [(mode, i, min(i + B, hi_)) for i in range(lo_, hi_, B)]
            t1 = time.time(); bad = []; done = 0
            for b in pool.imap_unordered(_work, jobs):
                bad += b; done += 1
                if done % 50 == 0:
                    print(f'  {mode}: {done}/{len(jobs)} blocks ({time.time() - t1:.0f}s)', flush=True)
            check(not bad, f'{mode}: failing cases {bad[:5]}')
            led.append(dict(id=f'P145c2-{mode}', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                            what=f'(C2) on {len(Kr)} K rows x 32 cases = {32 * len(Kr)} cases, exact theta, region {mode}; (C3) by the mirror'))
            print(f'{mode}: {32 * (hi_ - lo_)} cases verified ({time.time() - t1:.0f}s)', flush=True)

if ONLY is None:
    os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
    json.dump(led, open(os.path.join(R_, 'out', 'ledger_core_t23.json'), 'w'), indent=1)
    print(f'VERIFIED ({time.time() - t00:.0f}s)')
else:
    print(f'PARTIAL CHECK PASSED for {ONLY} (not a verification: no ledger written)')
