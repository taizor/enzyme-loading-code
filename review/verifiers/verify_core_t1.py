"""Independent verifier for P145 / Proposition S123 (C1): the U parts of the kind-(d) tails whose letter on tier L - 1 is
one of the twelve letters with g = +-n, below it the alternating word S1 on tiers j + 1..L - 2 (at least three tiers), in
the four parity classes of j and T (v2.11).

    python3 review/verifiers/verify_core_t1.py [--workers 2] [--only SETUP,oddodd,oddeven,evenodd,eveneven] [--reps a:b]

Reads research/TIER_LETTER_DATABASE.json (verify_letter_algebra.py), certificates/generator_cones.json
(verify_generator_cones.py), certificates/core_t1.json, lib/core_d.py, lib/core_t.py, lib/c1.py, lib/c1t.py, lib/letters.py, lib/exact.py; nothing
under code/, no pickles, no floating point (the sample-point shortcut of lib/c1.py only ever refuses to certify).

SETUP: the tails are rebuilt with lib/core_t.tails_t (the generator formula against the letter blocks is checked by
verify_core_t23.py on the same construction); 19,920 distinct U parts with a nonzero u1 or u2; the U parts are closed under
the mirror of Lemma S72 ((f, u1, u2) -> (f, u2, u1) with V1 <-> V2) without fixed points; the certificate lists one
representative of each pair (9,960) and all four parity classes; the two similarities of every class are exchanged by
V1 <-> V2, so a representative at similarity s stands for its partner at similarity 1 - s (the test is symmetric in the
two components of d). The mirror is used once: 2 x 9,960 representative cases per class stand for 4 x 9,960 cases.
Region facts: hd - 1 = W - n_L >= 0 (theta_{L-1} = hn/hd with a positive denominator); Mix = (3 Bj + K3)/4.
Classes: for every representative and similarity, the certified region (Bj unless listed) passes the test of lib/c1.py
(RegionTop: theta_{L-1} exact, no rho); no failure is listed; every case is present exactly once.
Premises (notes/TOP_PARAMETRIZATION.md, notes/P145_CORE_T1.md): the S1 family and the whole word (P, p) (verify_premises.py
TOP); the regions Bj = beta_j, BL1x = beta_{L-1}, K3 = beta_L for odd T and K3 <= beta - 1 for even T, each below W* + 1;
the prefix relaxation (Zt, D) (containment, TOP_PARAMETRIZATION.md section 4); the sided bounds of h_{j-1} (Lemma S68,
Proposition S92 step 2); theta_{L-1} exact (Proposition S123). Writes review/out/ledger_core_t1.json when all sections run.
"""
import hashlib, json, os, sys, time
from multiprocessing import Pool
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
from exact import check
import core_d as K
import c1
import c1t
import core_t

ARGS = sys.argv[1:]
WORKERS = int(ARGS[ARGS.index('--workers') + 1]) if '--workers' in ARGS else 2
ONLY = ARGS[ARGS.index('--only') + 1].split(',') if '--only' in ARGS else None
REPS = tuple(map(int, ARGS[ARGS.index('--reps') + 1].split(':'))) if '--reps' in ARGS else None
if REPS and ONLY is None:
    sys.exit('--reps needs --only')
run = lambda s: ONLY is None or s in ONLY
t00 = time.time()
db = K.load_db()
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
cert = json.load(open(os.path.join(R_, 'certificates', 'core_t1.json')))
S, R, Cl, Gs, tl = core_t.tails_t(db, gc['types']['mid']['generators'], gc['types']['last']['generators'])
Ul = c1.u_parts(tl)
digest = hashlib.sha256('\n'.join('|'.join(str(x) for x in u) for u in Ul).encode()).hexdigest()
reps, partner = c1.representatives(Ul)
led = []

if run('SETUP'):
    check(len(Ul) == 19920, '19,920 distinct U parts')
    check(all(partner[partner[i]] == i and partner[i] != i for i in range(len(Ul))), 'mirror pairs without fixed points')
    check(cert['u_digest'] == digest and cert['u_parts'] == len(Ul) and cert['representatives'] == reps,
          'certificate: U parts and representatives = those built here')
    check(len(reps) == 9960 and set(cert['classes']) == {a + b for a, b in c1.CLASSES}, 'certificate: 9,960 representatives, all four parity classes')
    check(cert.get('cascade') == c1t.CASCADE_TOP, 'certificate: the cascade of lib/c1.py')
    for jp, tp in c1.CLASSES:
        Rg = c1t.RegionTop('Bj', jp == 'odd', tp == 'odd')
        s0, s1 = [tuple(str(x) for x in s) for s in Rg.sims]
        check(s1 == (s0[0], s0[2], s0[1]), f'{jp}{tp}: the two similarities are exchanged by V1 <-> V2')
        for nm in c1t.CASCADE_TOP:
            Rn = c1t.RegionTop(nm, jp == 'odd', tp == 'odd', rational=nm.startswith('Mix'))
            check(Rn.pos(Rn.hd - 1), f'{jp}{tp} {nm}: hd >= 1')
            check(Rn.RB is None and str(Rn.hn) == str(Rn.ctx.gens()[5] + 2), f'{jp}{tp} {nm}: theta = (n_L + 1)/hd exactly, no rho')
        Rm = c1t.RegionTop('Mix:3:4', jp == 'odd', tp == 'odd', rational=True)
        Rb = c1t.RegionTop('Bj', jp == 'odd', tp == 'odd', rational=True)
        Rk = c1t.RegionTop('K3', jp == 'odd', tp == 'odd', rational=True)
        check((4 * Rm.B - 3 * Rb.B - Rk.B).is_zero(), f'{jp}{tp}: Mix = (3 Bj + K3)/4')
    led.append(dict(id='P145-SETUP', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                    what='19,920 U parts rebuilt; mirror pairs (9,960 representatives); similarities exchanged; region facts'))
    print(f'SETUP passed ({time.time() - t00:.0f}s)', flush=True)

_U = None; _R = {}


def _init(ser):
    global _U
    C = K.ctx9()
    _U = [tuple(C.from_dict({tuple(k): v for k, v in x}) for x in u) for u in ser]


def _work(job):
    cls, items = job
    bad = []
    for i, s, nm in items:
        key = (cls, nm)
        if key not in _R:
            _R[key] = c1t.RegionTop(nm, cls[0] == 'odd', cls[1] == 'odd', rational=nm.startswith('Mix'))
        if not _R[key].case(_U[i], s):
            bad.append((i, s, nm))
    return bad


todo = [c for c in c1.CLASSES if run(c[0] + c[1])]
if todo:
    ser = [tuple(tuple((tuple(k), v) for k, v in x.to_dict().items()) for x in u) for u in Ul]
    lo, hi = REPS or (0, len(reps))
    with Pool(WORKERS, initializer=_init, initargs=(ser,)) as pool:
        for cls in todo:
            c = cls[0] + cls[1]
            C_ = cert['classes'][c]
            check(C_['failures'] == [], f'{c}: no failure listed')
            check(set(C_['region']) <= {f'{i}:{s}' for i in reps for s in (0, 1)} and
                  all(v in c1t.CASCADE_TOP for v in C_['region'].values()), f'{c}: listed cases and regions valid')
            items = [(i, s, C_['region'].get(f'{i}:{s}', 'Bj')) for i in reps[lo:hi] for s in (0, 1)]
            check(sum(C_['counts'].get(nm, 0) for nm in c1t.CASCADE_TOP) == 2 * len(reps) and C_['counts'].get('null', 0) == 0, f'{c}: case count')
            B = 30; t1 = time.time(); bad = []
            for b in pool.imap_unordered(_work, [(cls, items[k:k + B]) for k in range(0, len(items), B)]):
                bad += b
            check(not bad, f'{c}: failing cases {bad[:5]}')
            check(len(items) == 2 * (hi - lo) and len({(i, s_) for i, s_, _ in items}) == len(items), f'{c}: every case once')
            led.append(dict(id=f'P145-{c}', status='INDEPENDENT_CERTIFICATE_VERIFIED',
                            what=f'(C1) for {len(items)} representative cases (= {2 * len(items)} cases with the mirror), class {c}'))
            print(f'{c}: {len(items)} representative cases verified ({time.time() - t1:.0f}s)', flush=True)

if ONLY is None:
    os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
    json.dump(led, open(os.path.join(R_, 'out', 'ledger_core_t1.json'), 'w'), indent=1)
    print(f'VERIFIED ({time.time() - t00:.0f}s)')
else:
    print(f'PARTIAL CHECK PASSED for {ONLY} (not a verification: no ledger written)')
