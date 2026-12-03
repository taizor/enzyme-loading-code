"""v2.11 (P145 / Proposition S123 (C1)): search the region that settles (C1) for every U part of the top-tier kind-(d)
tails (lib/core_d.tails_t), in the four parity classes; one U part of each mirror pair (Lemma S72), both similarities.
Writes certificates/core_t1.json.

    python3 review/generators/gen_v211_core_t1.py [--workers 2]

Cascade per case (lib/c1t.CASCADE_TOP): Bj, then BL1x = beta_{L-1}, then K3 (beta_L for odd T, beta - 1 for even T), then
Mix:3:4 = (3 Bj + K3)/4; theta_{L-1} exact, no rho. Checkpoint: review/out/core_t1_partial.json (resumed when the U-part
digest is unchanged).
"""
import hashlib, json, os, sys, time
from multiprocessing import Pool
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import core_d as K
import c1
import c1t
import core_t

ARGS = sys.argv[1:]
WORKERS = int(ARGS[ARGS.index('--workers') + 1]) if '--workers' in ARGS else 2
_U = None; _R = {}


def _init(ser):
    global _U
    C = K.ctx9()
    _U = [tuple(C.from_dict({tuple(k): v for k, v in x}) for x in u) for u in ser]


def _work(job):
    cls, idx = job
    out = {}
    for i in idx:
        for s in (0, 1):
            res = None
            for nm in c1t.CASCADE_TOP:
                key = (cls, nm)
                if key not in _R:
                    _R[key] = c1t.RegionTop(nm, cls[0] == 'odd', cls[1] == 'odd', rational=nm.startswith('Mix'))
                if _R[key].case(_U[i], s):
                    res = nm
                    break
            out[f'{i}:{s}'] = res
    return cls, out


if __name__ == '__main__':
    t0 = time.time()
    db = K.load_db()
    gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
    S, R, Cl, Gs, tl = core_t.tails_t(db, gc['types']['mid']['generators'], gc['types']['last']['generators'])
    Ul = c1.u_parts(tl)
    reps, partner = c1.representatives(Ul)
    digest = hashlib.sha256('\n'.join('|'.join(str(x) for x in u) for u in Ul).encode()).hexdigest()
    print(f'{len(Ul)} U parts, {len(reps)} mirror representatives, digest {digest[:16]} ({time.time() - t0:.0f}s)', flush=True)
    ser = [tuple(tuple((tuple(k), v) for k, v in x.to_dict().items()) for x in u) for u in Ul]
    part = os.path.join(R_, 'out', 'core_t1_partial.json')
    os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
    done = json.load(open(part)) if os.path.exists(part) else {}
    if done.get('digest') != digest:
        done = dict(digest=digest, res={})
    B = 30
    jobs = [(cls, reps[i:i + B]) for cls in c1.CLASSES for i in range(0, len(reps), B)
            if f'{cls[0]}{cls[1]}:{reps[i]}:0' not in done['res']]
    with Pool(WORKERS, initializer=_init, initargs=(ser,)) as pool:
        for k_, (cls, out) in enumerate(pool.imap_unordered(_work, jobs)):
            done['res'].update({f'{cls[0]}{cls[1]}:{kk}': v for kk, v in out.items()})
            json.dump(done, open(part, 'w'))
            if k_ % 10 == 0:
                print(f'{len(done["res"])} / {8 * len(reps)} cases ({time.time() - t0:.0f}s)', flush=True)
    cert = dict(version='v2.11', u_digest=digest, u_parts=len(Ul), representatives=reps, cascade=c1t.CASCADE_TOP, classes={})
    for cls in c1.CLASSES:
        c = f'{cls[0]}{cls[1]}'
        res = {k.split(':', 1)[1]: v for k, v in done['res'].items() if k.startswith(c + ':')}
        assert len(res) == 2 * len(reps)
        cert['classes'][c] = dict(region={k: v for k, v in res.items() if v != 'Bj'}, failures=sorted(k for k, v in res.items() if v is None),
                                  counts={nm: sum(1 for v in res.values() if v == nm) for nm in c1t.CASCADE_TOP + [None]})
        print(c, cert['classes'][c]['counts'], flush=True)
    json.dump(cert, open(os.path.join(R_, 'certificates', 'core_t1.json'), 'w'), indent=1)
    print(f'done ({time.time() - t0:.0f}s)')
