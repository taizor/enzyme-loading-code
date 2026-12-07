"""exploration v2.25: Step 1 of Proposition S139 on the region of lib/uparts.py (cut L - 1 from lib/cut1.levels), LP search.
usage: python3 explore/v225/s139_step1.py OUT.pkl"""
import sys, os, json, pickle, time, itertools
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v221')
import sympy as sp, core_d as K, lev2 as L2, uparts as U, cut1 as C1
from u_cert import lp
from multiprocessing import get_context
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
ST = L2.starts(db, gc); CO = L2.lastcols(db, gc)
SPLIT = {'first-017', 'first-018', 'first-021', 'first-022'}
base = (1 + U.A, 1 + U.B, 1 + U.C)


def cert(F, gens):
    return [] if U.nonneg(F) else lp(F, gens)


def work(item):
    key, tf, tU = item
    res = []
    for todd in (0, 1):
        f = U.forms(*base, todd)
        cv = lambda e: L2.to_region(e, base[1], base[2], f['fW'], f['n0'], U.one)
        _, (X3, Z3, P3) = C1.levels(f, base[0], base[1], todd)
        F0 = cv(tf)
        parts = [L2.pieces_nd(-cv(t[0]), -cv(t[1]), X3, Z3, todd) for t in tU]
        ms = []
        for combo in itertools.product(*parts):
            Fx = F0 - sum((b for _, b, _ in combo), 0 * U.one)
            pc = [x for _, _, c in combo for x in c]
            m = cert(Fx, U.generators(f['G'], pc))
            if m is None:
                return key, None
            ms.append(m)
        res.append(ms)
    return key, res


if __name__ == '__main__':
    items = {}
    for s, st in ST.items():
        for g, col in CO.items():
            tf, tU, ql, qk = L2.pair(st, col, s in SPLIT)
            k = (str(tf), str(tU))
            items.setdefault(k, [tf, tU, []])[2].append((s, g))
    t0 = time.time()
    out = {}
    with get_context('fork').Pool(2) as P:
        for k, r in P.imap_unordered(work, [(k, v[0], v[1]) for k, v in items.items()]):
            out[k] = (items[k][2], r)
    fail = [k for k, v in out.items() if v[1] is None]
    print(len(out), 'keys', len(fail), 'fail', sum(len(out[k][0]) for k in fail), 'pairs failing', f'{time.time() - t0:.0f}s')
    for k in fail:
        print(sorted({g for s, g in out[k][0]}), len(out[k][0]))
    pickle.dump(out, open(sys.argv[1], 'wb'))
