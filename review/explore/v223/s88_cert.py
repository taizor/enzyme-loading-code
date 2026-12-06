"""Certificates for the class rising at L - 1 (Theorem S88), cut L - 2 (search; LP only as a search, checked exactly):
 K/P rows: k_1 >= 0, E >= 0, E - |s_c| >= 0 with E = k_1 (W - m - 1) - |k_2| (m + 1), m = 2 Pi_{L-2} - 2 (both parities);
 U parts: (C1) with the 8 pieces of h_{L-2} (X = (a+1) X' + a [T even], Z = (a+1) Z' + a [T odd], Pi_{L-2} = (a+1) Pi'),
 modes: base, split (27 subdomains), base4 / split4 (with T >= 4: S0 >= 10, S1 >= 5).
usage: python3 explore/v223/s88_cert.py OUT.json.gz"""
import sys, json, gzip, time
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v221')
import sympy as sp, core_d as K, uparts as U, deadparts as D
from u_cert import lp
from multiprocessing import get_context
n, W = K.n, K.W
a, b, c = U.a, U.b, U.c

def lvl2(f, fa, todd):
    return (fa + 1) * f['Xp'] + (0 if todd else fa), (fa + 1) * f['Zp'] + (fa if todd else 0), (fa + 1) * f['Pp']

def cert_u(u, fa, fb, fc, t4):
    out = []
    for todd in (0, 1):
        f = U.forms(fa, fb, fc, todd)
        G = f['G'] + ([U.S0 - 10, U.S1 - 5] if t4 else [])
        sf, s1, s2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in u)
        X, Z, P = lvl2(f, fa, todd)
        pl = []
        for nm, bnd, pc in U.pieces(-s1, -s2, X, Z, P, 1 - todd):
            F = sf - bnd
            m = [] if U.nonneg(F) else lp(F, U.generators(G, pc))
            if m is None:
                return None
            pl.append(m)
        out.append(pl)
    return out

def cert_kp(row, fa, fb, fc):
    out = []
    for todd in (0, 1):
        f = U.forms(fa, fb, fc, todd)
        sc, k1, k2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in row)
        if not U.nonneg(k1):
            return None
        E = D.alive_E(k1, U.absp(k2), f['fW'], (fa + 1) * f['Pp'])
        pl = []
        for F in (E, E - U.absp(sc)):
            m = [] if U.nonneg(F) else lp(F, U.generators(f['G'], []))
            if m is None:
                return None
            pl.append(m)
        out.append(pl)
    return out

def work(item):
    kind, key, v = item
    base = (1 + U.A, 1 + U.B, 1 + U.C)
    if kind == 'kp':
        r = cert_kp(v, *base)
        return kind, key, ({'mode': 'base', 'cert': r} if r is not None else {'mode': 'open'})
    for t4 in (False, True):
        r = cert_u(v, *base, t4)
        if r is not None:
            return kind, key, {'mode': 'base4' if t4 else 'base', 'cert': r}
        rs = []
        for nm, fa, fb, fc in U.subdomains()[1:]:
            r2 = cert_u(v, fa, fb, fc, t4)
            if r2 is None:
                rs = None
                break
            rs.append(r2)
        if rs is not None:
            return kind, key, {'mode': 'split4' if t4 else 'split', 'cert': rs}
    return kind, key, {'mode': 'open'}

if __name__ == '__main__':
    t0 = time.time()
    db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
    Rs = dict(K.rises(db, set(gc['types']['mid']['generators'])))
    Cl = dict(K.last_cols(db, set(gc['types']['last']['generators'])))
    tails = {}
    for ci, cvv in Cl.items():
        colv = sp.Matrix([sp.expand(e.subs(n, c)) for e in cvv])
        for rr, M in Rs.items():
            t = tuple((M.subs(n, b) * colv).applyfunc(sp.expand))
            if any(e != 0 for e in t):
                tails.setdefault(t, []).append([rr, ci])
    Up, KP = {}, {}
    for t in tails:
        if any(e != 0 for e in t[0:3]):
            Up['|'.join(str(e) for e in t[0:3])] = t[0:3]
        for row in (t[3:6], (t[6], t[8], t[7])):
            if any(e != 0 for e in row):
                KP['|'.join(str(e) for e in row)] = row
    items = [('u', k, v) for k, v in sorted(Up.items())] + [('kp', k, v) for k, v in sorted(KP.items())]
    print('tails', len(tails), 'U parts', len(Up), 'K/P rows', len(KP), flush=True)
    res = {'u': {}, 'kp': {}}
    with get_context('spawn').Pool(2, maxtasksperchild=100) as pool:
        for i, (kind, key, r) in enumerate(pool.imap_unordered(work, items, chunksize=8)):
            res[kind][key] = r
            if i % 300 == 0:
                print(i, round(time.time() - t0), flush=True)
    from collections import Counter
    print({k: Counter(v['mode'] for v in res[k].values()) for k in res}, round(time.time() - t0), flush=True)
    with gzip.open(sys.argv[1], 'wt') as fh:
        json.dump(res, fh, sort_keys=True)
