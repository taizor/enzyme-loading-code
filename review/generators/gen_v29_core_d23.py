"""v2.9 (P143 / Proposition S121): search the certifying lower bound for every case of (C2) on the kind-(d) K rows, in the
three regions, and write certificates/core_d23.json (compressed: lo = 0 by default, exceptions listed).

    python3 review/generators/gen_v29_core_d23.py [--workers 2] [--modes gen,j1n1,j1n2]

Checkpoint: review/out/core_d23_partial_<mode>.json after every block of rows; a rerun resumes from it (same row digest).
"""
import hashlib, json, os, sys, time
from multiprocessing import Pool
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import core_d as K
import c23

ARGS = sys.argv[1:]
WORKERS = int(ARGS[ARGS.index('--workers') + 1]) if '--workers' in ARGS else 2
MODES = ARGS[ARGS.index('--modes') + 1].split(',') if '--modes' in ARGS else ['gen', 'j1n1', 'j1n2']
_T = {}; _ROWS = None


def _init(rows_str):
    global _ROWS
    C = K.ctx9()
    _ROWS = [tuple(C.from_dict({tuple(k): v for k, v in x}) for x in r) for r in rows_str]


def _work(job):
    mode, i0, i1 = job
    if mode not in _T:
        _T[mode] = c23.Tester(mode)
    out = {}
    for i in range(i0, i1):
        for (si, s1, s2), lo in _T[mode].row(_ROWS[i]).items():
            out[f'{i}:{si}:{s1}:{s2}'] = lo
    return mode, i0, i1, out


if __name__ == '__main__':
    t0 = time.time()
    db = K.load_db()
    gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
    S, R, Cl, Gs, tl = K.tails(db, gc['types']['mid']['generators'], gc['types']['last']['generators'])
    Kr, Pr = K.row_sets(tl)
    keyrows = [tuple(str(x) for x in r) for r in Kr]
    digest = hashlib.sha256('\n'.join('|'.join(r) for r in keyrows).encode()).hexdigest()
    print(f'{len(tl)} tails, {len(Kr)} K rows, {len(Pr)} P rows, digest {digest[:16]} ({time.time() - t0:.0f}s)', flush=True)
    rows_ser = [tuple(tuple((tuple(k), v) for k, v in x.to_dict().items()) for x in r) for r in Kr]
    cert_path = os.path.join(R_, 'certificates', 'core_d23.json')
    cert = json.load(open(cert_path)) if os.path.exists(cert_path) else {}
    if cert.get('row_digest') != digest:
        cert = dict(version='v2.9', row_digest=digest, rows=len(Kr), cases_per_row=32, domains={})
    os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
    with Pool(WORKERS, initializer=_init, initargs=(rows_ser,)) as pool:
        for mode in MODES:
            part = os.path.join(R_, 'out', f'core_d23_partial_{mode}.json')
            done = json.load(open(part)) if os.path.exists(part) else {}
            if done.get('digest') != digest:
                done = dict(digest=digest, blocks={}, res={})
            B = 48
            jobs = [(mode, i, min(i + B, len(Kr))) for i in range(0, len(Kr), B) if str(i) not in done['blocks']]
            t1 = time.time()
            for md, i0, i1, out in pool.imap_unordered(_work, jobs):
                done['res'].update(out); done['blocks'][str(i0)] = i1
                json.dump(done, open(part, 'w'))
                print(f'{mode}: rows {len(done["blocks"]) * B} / {len(Kr)} ({time.time() - t1:.0f}s)', flush=True)
            res = done['res']
            assert len(res) == 32 * len(Kr)
            fails = sorted(k for k, v in res.items() if v < 0)
            exc = {k: v for k, v in res.items() if v > 0}
            cert['domains'][mode] = dict(cases=len(res), failures=fails, nonzero_lower_bounds=exc,
                                         lower_bound_counts={str(v): sum(1 for x in res.values() if x == v) for v in sorted(set(res.values()))},
                                         seconds=round(time.time() - t1))
            json.dump(cert, open(cert_path, 'w'), indent=1)
            print(f'{mode}: {len(res)} cases, {len(fails)} failures, lower bounds {cert["domains"][mode]["lower_bound_counts"]}', flush=True)
    print(f'done ({time.time() - t0:.0f}s)')
