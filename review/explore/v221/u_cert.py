"""Search (LP, scipy) for the certificates of (C1) on the U parts; output certificates/u_parts_cert.json.gz.
The LP is only a search: every multiplier is rounded to a rational and checked exactly (lib/uparts.check_mult);
review/verifiers/verify_uparts.py re-checks everything from the database.
usage: python3 explore/v221/u_cert.py OUT.json.gz"""
import sys, time, json, gzip, pickle
sys.path.insert(0, 'lib')
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from multiprocessing import get_context
import uparts as U

DENS = (1, 2, 4, 8, 16, 64, 256, 1024, 4096)


def lp(F, gens):
    mons = set(F.monoms())
    for g in gens:
        mons |= set(g.monoms())
    mons = sorted(mons)
    mi = {m: i for i, m in enumerate(mons)}
    Am = np.zeros((len(mons), len(gens)))
    fv = np.zeros(len(mons))
    for m, x in zip(F.monoms(), F.coeffs()):
        fv[mi[m]] = float(x)
    for k, g in enumerate(gens):
        for m, x in zip(g.monoms(), g.coeffs()):
            Am[mi[m], k] = float(x)
    for obj in (np.zeros(len(gens)), np.ones(len(gens))):
        sol = linprog(obj, A_ub=Am, b_ub=fv, bounds=(0, None), method='highs')
        if sol.status != 0:
            return None
        for den in DENS:
            mult = []
            for k, x in enumerate(sol.x):
                q = Fraction(max(0.0, float(x))).limit_denominator(den)
                if q:
                    mult.append((k, q.numerator, q.denominator))
            if U.check_mult(F, gens, mult):
                return mult
    return None


def prove_on(u, fa, fb, fc):
    cert = []
    for todd in (0, 1):
        f = U.forms(fa, fb, fc, todd)
        sf, s1, s2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in u)
        pc_list = []
        for name, bnd, pc in U.pieces(-s1, -s2, f['Xp'], f['Zp'], f['Pp'], todd):
            F = sf - bnd
            if U.nonneg(F):
                pc_list.append([])
                continue
            mult = lp(F, U.generators(f['G'], pc))
            if mult is None:
                return None
            pc_list.append(mult)
        cert.append(pc_list)
    return cert


def work(item):
    key, u = item
    fa, fb, fc = 1 + U.A, 1 + U.B, 1 + U.C
    fz, Xp = U.crude_z(fa, fb, fc)
    sf, s1, s2 = (U.tofl(x, fa, fb, fc, fz - 1) for x in u)
    if U.nonneg(sf - Xp * (U.absp(s1) + U.absp(s2))):
        return key, 'crude'
    r = prove_on(u, fa, fb, fc)
    if r is not None:
        return key, {'dom': 0, 'cert': r}
    out = []
    for i, (nm, fa, fb, fc) in enumerate(U.subdomains()[1:], 1):
        r = prove_on(u, fa, fb, fc)
        if r is None:
            return key, 'open'
        out.append(r)
    return key, {'dom': 'split', 'cert': out}


if __name__ == '__main__':
    t0 = time.time()
    T = pickle.load(open('/tmp/w/rise2_tails.pkl', 'rb'))
    Up = {}
    for t in T:
        if any(e != 0 for e in t[0:3]):
            Up.setdefault(tuple(str(e) for e in t[0:3]), t[0:3])
    items = sorted(Up.items())
    print('U parts', len(items), flush=True)
    res = {}
    with get_context('spawn').Pool(2, maxtasksperchild=200) as pool:
        for i, (k, r) in enumerate(pool.imap_unordered(work, items, chunksize=20)):
            res['|'.join(k)] = r
            if i % 2000 == 0:
                print(i, sum(1 for v in res.values() if v == 'open'), round(time.time() - t0), flush=True)
    st = {}
    for v in res.values():
        s = v if isinstance(v, str) else ('base' if v['dom'] == 0 else 'split')
        st[s] = st.get(s, 0) + 1
    print('summary', st, round(time.time() - t0), flush=True)
    with gzip.open(sys.argv[1], 'wt') as fh:
        json.dump(res, fh, sort_keys=True)
