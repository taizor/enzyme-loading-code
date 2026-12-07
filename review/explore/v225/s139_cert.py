"""Certificates for Proposition S139 (LP search, checked exactly). usage: python3 explore/v225/s139_cert.py OUT.json.gz"""
import sys, os, json, gzip, time, itertools
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v221')
import sympy as sp, core_d as K, lev2 as L2, uparts as U, deadparts as D, cut1 as C1
from u_cert import lp
from multiprocessing import get_context
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
ST = L2.starts(db, gc); CO = L2.lastcols(db, gc)
base = (1 + U.A, 1 + U.B, 1 + U.C); base2 = (1 + D.A2, 1 + D.B2, 1 + D.C2)


def cert(F, gens):
    m = [] if U.nonneg(F) else lp(F, gens)
    if m is None:
        raise RuntimeError('no certificate')
    return m


def regs(todd):
    f = U.forms(*base, todd)
    cv = lambda e: L2.to_region(e, base[1], base[2], f['fW'], f['n0'], U.one)
    _, (X3, Z3, P3) = C1.levels(f, base[0], base[1], todd)
    return f, cv, X3, Z3


def step1(tf, tU):
    res = []
    for todd in (0, 1):
        f, cv, X3, Z3 = regs(todd)
        parts = [L2.pieces_nd(-cv(t[0]), -cv(t[1]), X3, Z3, todd) for t in tU]
        res.append([cert(cv(tf) - sum((b for _, b, _ in cb), 0 * U.one), U.generators(f['G'], [x for _, _, c in cb for x in c]))
                    for cb in itertools.product(*parts)])
    return res


def kpcert(ql, qk):
    res = []
    for todd in (0, 1):
        f, cv, X3, Z3 = regs(todd)
        res.append(cert(cv(qk) - U.absp(cv(ql[0])) - U.absp(cv(ql[1])), U.generators(f['G'], [])))
    return res


def special(s, g):
    st = ST[s]; tf, tU, ql, qk = L2.pair(st, CO[g], s in L2.SPLIT)
    assert len(tU) == 1
    rec = {'alive': [], 'dead': []}
    for todd in (0, 1):
        f, cv, X3, Z3 = regs(todd)
        q = cv(qk) - U.absp(cv(ql[0])) - U.absp(cv(ql[1]))
        pcs = L2.pieces_nd(-cv(tU[0][0]), -cv(tU[0][1]), X3, Z3, todd)
        rec['alive'].append([[cert(cv(tf) - bnd + cv(ell) * q, U.generators(f['G'], pc)) for _, bnd, pc in pcs] for _, ell in L2.kp_sources(st)])
    tau0 = st['KP'] is None
    oi = 0 if st['PU'] is None else (1 if st['KU'] is None else None)     # C1 stop (offset u_1) without PU, FC (u_2) without KU
    for todd in (0, 1):
        f, cv, X3, Z3 = regs(todd)
        u1, u2 = cv(tU[0][0]), cv(tU[0][1])
        rec['dead'].append([[cert(cv(tf) - C, U.generators(f['G'], pc)) for _, C in L2.dead_chains_cut(f, base[0], base[1], todd, v, tau0, oi)]
                            for _, v, pc in L2.dpieces(-u1, -u2)])
        for tauodd in (0, 1):
            f2 = D.tau_forms(*base2, todd, tauodd)
            cv2 = lambda e: L2.to_tau(e, base2[1], base2[2], f2['fW'], f2['n0'])
            u1, u2 = cv2(tU[0][0]), cv2(tU[0][1])
            rec['dead'].append([[cert(cv2(tf) - C, D.generators2(f2['G'], pc)) for _, C in L2.dead_chains_tau(f2, base2[0], base2[1], todd, tauodd, v, oi)]
                                for _, v, pc in L2.dpieces(-u1, -u2)])
    return rec


def work(item):
    kind, key, args = item
    try:
        return kind, key, (step1(*args) if kind == 's1' else kpcert(*args) if kind == 'kp' else special(*args))
    except RuntimeError as e:
        return kind, key, None


if __name__ == '__main__':
    SPEC = {'last-175', 'last-181', 'last-247', 'last-255'}
    items = {}
    for s, st in ST.items():
        for g, col in CO.items():
            tf, tU, ql, qk = L2.pair(st, col, s in L2.SPLIT)
            if g in SPEC and tU:
                items[('sp', f'{s}|{g}')] = (s, g)
            else:
                items.setdefault(('s1', f'{tf}|{tU}'), (tf, tU))
    for g, col in CO.items():
        if any(e != 0 for e in col[6:9]):
            items[('kp', g)] = ((col[6], col[7]), col[8])
    if len(sys.argv) > 2:
        items = {k: v for k, v in items.items() if k[0] in sys.argv[2].split(',')}
    print(len(items), 'items', flush=True)
    out = {'s1': {}, 'kp': {}, 'sp': {}}
    t0 = time.time(); nf = 0
    with get_context('fork').Pool(2) as P:
        for kind, key, r in P.imap_unordered(work, [(k[0], k[1], v) for k, v in items.items()]):
            out[kind][key] = r
            if r is None:
                nf += 1; print('FAIL', kind, key, flush=True)
    print({k: len(v) for k, v in out.items()}, nf, 'fail', f'{time.time() - t0:.0f}s')
    with gzip.open(sys.argv[1], 'wt') as fh:
        json.dump(out, fh, sort_keys=True)
