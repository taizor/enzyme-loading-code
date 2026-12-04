"""Independent verifier for P146b_c2 / Proposition S124 (b) (C2) and (C3): j = L - 3, the suffix has two tiers; both
families of the twelve-letter kind (d): the letter on tier L - 1 with the one-tier word S1 = tier j + 1 below it (top), and
the letter on tier j + 1 with the one-tier word = tier L - 1 above it (j1) (v2.12).

    python3 review/verifiers/verify_core_b23.py [--workers 2] [--only SETUP,top,j1] [--rows a:b]

Reads research/TIER_LETTER_DATABASE.json, certificates/generator_cones.json, lib/core_d.py, lib/core_t.py, lib/short.py,
lib/letters.py, lib/exact.py; nothing under code/, no pickles, no floating point, no certificate (no choice: every case is
recomputed).
SETUP: the one-tier similarities from the carriers (Lemma S93 composition, k = 1): exactly (-(n + 1), -n, 0) and
(-(n + 1), 0, -n); the j1 generators equal the actual level-2 block of their letter (size m) applied to D_{G,V} c_dead with
KP part rho c_kp (zeta, 1) (Lemma S99 (d)); the top generators are those of verify_core_t23.py (same construction); 12,096 K
and 12,096 P rows per family, the P rows are the mirror images of the K rows and the two similarities are exchanged by
V1 <-> V2, so (C3) is (C2) on the K rows (used once); region facts W >= n_L, W >= n_{L-1}; theta_{j+1} =
(theta_{L-1} + n_{L-1})/(W - n_{L-1} + 1) symbolically (Lemma S99 recursion) equals hn/hd of lib/short.py.
top, j1: every K row in each region gen, j1n1, j1n2 at 2 similarities x 4 signs passes E1 >= 0 and E0 >= 0 (lib/short.py:
theta exact, rho >= rho_bar). Premises: notes/P146_SHORT.md. Writes review/out/ledger_core_b23.json when all sections run.
"""
import hashlib, json, os, sys, time
from multiprocessing import Pool
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import core_d as K
import short
import core_t

ARGS = sys.argv[1:]
WORKERS = int(ARGS[ARGS.index('--workers') + 1]) if '--workers' in ARGS else 2
ONLY = ARGS[ARGS.index('--only') + 1].split(',') if '--only' in ARGS else None
ROWS = tuple(map(int, ARGS[ARGS.index('--rows') + 1].split(':'))) if '--rows' in ARGS else None
if ROWS and ONLY is None:
    sys.exit('--rows needs --only')
run = lambda s: ONLY is None or s in ONLY
t00 = time.time()
n = K.n
db = K.load_db()
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
mid, last = gc['types']['mid']['generators'], gc['types']['last']['generators']
built = {f: short.tails(f, db, mid, last) for f in short.FAMILIES}
rows = {f: K.row_sets(built[f][4]) for f in short.FAMILIES}
led = []
for f in short.FAMILIES:
    print(f'{f}: {len(built[f][4])} tails, {len(rows[f][0])} K rows, {len(rows[f][1])} P rows ({time.time() - t00:.0f}s)', flush=True)

if run('SETUP'):
    S = built['top'][0]
    nn = sp.Symbol('nn')
    for nm in K.ALT:                                   # a word of one tier is one carrier (Lemma S108, k = 1)
        g_, a_, b_ = (sp.sympify(x).subs(n, nn) for x in S[nm][:3])
        check(sp.expand(g_ + nn + 1) == 0 and {sp.expand(a_), sp.expand(b_)} == {0, -nn}, f'carrier {nm}: (-(n + 1), offsets 0, -n)')
    sims = {tuple(sp.expand(x) for x in s) for s in short.one_tier_sims(nn)}
    check(sims == {(-(nn + 1), -nn, 0), (-(nn + 1), 0, -nn)}, 'the two exact one-tier similarities')
    Cl, Gs = dict(built['j1'][2]), built['j1'][3]
    for (lab, g) in Gs:
        ci, nm = lab[0], lab[1]
        cv = [sp.sympify(e).subs(n, K.c) for e in Cl[ci]]
        v = K.dead(cv, K.G, K.V1, K.V2)
        if len(lab) == 4:
            r0 = K.R1 * cv[8]
            v[6:9] = [r0 * lab[2] * K.T1, r0 * lab[3] * K.T1, r0]
        w_ = (S[nm][4].subs({n: K.m}) * sp.Matrix(v)).applyfunc(sp.expand)
        check(list(w_) == g, f'j1 generator {lab}: Lemma S99 (d) formula = letter block applied')
        check((len(lab) == 4) == (nm[:2] in ('FC', 'C1')), f'j1 generator {lab}: zeta corners exactly for FC and C1')
    check(sorted({lab[1] for lab, _ in Gs}) == sorted(core_t.twelve(S)), 'j1: the twelve letters')
    for f in short.FAMILIES:
        Kr, Pr = rows[f]
        check((len(Kr), len(Pr)) == (12096, 12096), f'{f}: K and P row counts')
        check(sorted(tuple(str(x) for x in K.mirror_row(p)) for p in Pr) == sorted(tuple(str(x) for x in r) for r in Kr),
              f'{f}: Lemma S72, the P rows are the mirror images of the K rows')
        for mode in ('gen', 'j1n1', 'j1n2'):
            Dm = short.domain_short(mode, f)
            s0, s1 = [tuple(str(x) for x in s) for s in Dm['sims']]
            check(s1 == (s0[0], s0[2], s0[1]), f'{f} {mode}: the two similarities are exchanged by V1 <-> V2')
            av_, cv_, Wd_, let_ = Dm['subs']
            word_ = -Dm['sims'][0][0] - 1
            check({tuple(str(x) for x in s_) for s_ in Dm['sims']} == {(str(-(word_ + 1)), str(-word_), '0'), (str(-(word_ + 1)), '0', str(-word_))},
                  f'{f} {mode}: the two exact one-tier similarities of the word')
            if f == 'top':
                check(Dm['rho'] is None and (Dm['hn'] - (cv_ + 1)).is_zero() and (Dm['hd'] - (Wd_ - cv_ + 1)).is_zero(),
                      f'{f} {mode}: theta_{{L-1}} exact, no rho')
            else:
                check((Dm['hd'] - (Wd_ - cv_ + 1) * (Wd_ - word_ + 1)).is_zero() and
                      (Dm['hn'] - ((cv_ + 1) + word_ * (Wd_ - cv_ + 1))).is_zero(), f'{f} {mode}: theta_{{j+1}} = hn/hd (Lemma S99 recursion)')
                check((Dm['rho'] - (Wd_ - word_ + 1)).is_zero(), f'{f} {mode}: rho_bar = W - n_{{L-1}} + 1')
            for nm_, q in Dm['lowfacts'].items():
                check(q.is_zero() or min(q.coeffs()) >= 0, f'{f} {mode}: region fact {nm_} >= 0')
    Wsym, cs, ms = sp.symbols('W c m')
    thL = (cs + 1) / (Wsym - cs + 1)
    th1 = sp.cancel((thL + ms) / (Wsym - ms + 1))
    check(sp.cancel(th1 - ((cs + 1) + ms * (Wsym - cs + 1)) / ((Wsym - cs + 1) * (Wsym - ms + 1))) == 0,
          'theta_{j+1} = (theta_{L-1} + n_{L-1})/(W - n_{L-1} + 1) = hn/hd of lib/short.py')
    led.append(dict(id='P146b_c2-SETUP', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                    what=f'one-tier similarities; {len(Gs)} j1 generators = letter blocks; 12,096 K and P rows per family, P = mirror(K); region facts; theta recursion'))
    print(f'SETUP passed ({time.time() - t00:.0f}s)', flush=True)

_ROWS = None
_T = {}


def _init(rows_ser):
    global _ROWS
    C = K.ctx9()
    _ROWS = {f: [tuple(C.from_dict({tuple(k): v for k, v in x}) for x in r) for r in rs] for f, rs in rows_ser.items()}


def _work(job):
    f, mode, i0, i1 = job
    if (f, mode) not in _T:
        _T[(f, mode)] = short.TesterShort(mode, f)
    bad = []
    for i in range(i0, i1):
        res = _T[(f, mode)].row(_ROWS[f][i])
        check(len(res) == 8, 'two similarities x four signs')
        bad += [(i, k) for k, v in res.items() if v != 0]
    return bad


fams = [f for f in short.FAMILIES if run(f)]
if fams:
    ser = {f: [tuple(tuple((tuple(k), v) for k, v in x.to_dict().items()) for x in r) for r in rows[f][0]] for f in fams}
    with Pool(WORKERS, initializer=_init, initargs=(ser,)) as pool:
        for f in fams:
            for mode in ('gen', 'j1n1', 'j1n2'):
                lo_, hi_ = ROWS or (0, len(rows[f][0]))
                jobs = [(f, mode, i, min(i + 96, hi_)) for i in range(lo_, hi_, 96)]
                t1 = time.time(); bad = []
                for b in pool.imap_unordered(_work, jobs):
                    bad += b
                check(not bad, f'{f} {mode}: failing cases {bad[:5]}')
                led.append(dict(id=f'P146b_c2-{f}-{mode}', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                                what=f'(C2) on {hi_ - lo_} K rows x 8 cases = {8 * (hi_ - lo_)} cases, family {f}, region {mode}; (C3) by the mirror'))
                print(f'{f} {mode}: {8 * (hi_ - lo_)} cases verified ({time.time() - t1:.0f}s)', flush=True)

if ONLY is None:
    os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
    json.dump(led, open(os.path.join(R_, 'out', 'ledger_core_b23.json'), 'w'), indent=1)
    print(f'VERIFIED ({time.time() - t00:.0f}s)')
else:
    print(f'PARTIAL CHECK PASSED for {ONLY} (not a verification: no ledger written)')
