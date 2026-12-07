"""Certificates for Proposition S137 (search; LP only as a search, checked exactly). usage: python3 explore/v225/s137_cert.py OUT.json.gz"""
import sys, json, gzip
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v221')
import sympy as sp, core_d as K, uparts as U, deadparts as D, cut1 as C1
from u_cert import lp
n = K.n; c = U.c
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
G = set(gc['types']['last']['generators'])
tails = {}
for r in db['types']['last']:
    if r['id'] in G and K.ncols(r) == 3:
        E = K.s53(r)
        t = tuple(sp.expand(sp.sympify(E.get((s, '111111'), 0)).subs(n, c)) for s in K.L1)
        if any(e != 0 for e in t):
            tails.setdefault('|'.join(str(e) for e in t), (t, []))[1].append(r['id'])
base = (1 + U.A, 1 + U.B, 1 + U.C); base2 = (1 + D.A2, 1 + D.B2, 1 + D.C2)
def cert(F, gens):
    m = [] if U.nonneg(F) else lp(F, gens)
    if m is None: raise RuntimeError('no certificate')
    return m
out = {}
for key, (t, ids) in sorted(tails.items()):
    rec = {'ids': sorted(ids), 'kp': [], 'c1': None, 'alive': None, 'dead': None}
    rows = [r for r in (t[3:6], (t[6], t[8], t[7])) if any(e != 0 for e in r)]
    hasU = any(e != 0 for e in t[1:3])
    for todd in (0, 1):
        f = U.forms(*base, todd)
        v = [U.tofl(x, *base, f['fW']) for x in t]
        rec['kp'].append([[cert(k1 - U.absp(k2), U.generators(f['G'], [])), cert(k1 - U.absp(sc), U.generators(f['G'], []))]
                          for sc, k1, k2 in [(v[3], v[4], v[5]), (v[6], v[8], v[7])] if any(not x.is_zero() for x in (sc, k1, k2))])
    if hasU:
        try:
            pl = []
            for todd in (0, 1):
                f = U.forms(*base, todd); sf, s1, s2 = (U.tofl(x, *base, f['fW']) for x in t[0:3])
                _, (X3, Z3, P3) = C1.levels(f, base[0], base[1], todd)
                pl.append([cert(sf - bnd, U.generators(f['G'], pc)) for nm, bnd, pc in U.pieces(-s1, -s2, X3, Z3, P3, todd)])
            rec['c1'] = pl
        except RuntimeError:
            al, de = [], []
            for todd in (0, 1):
                f = U.forms(*base, todd); v = [U.tofl(x, *base, f['fW']) for x in t]
                sf, s1, s2 = v[0:3]
                _, (X3, Z3, P3) = C1.levels(f, base[0], base[1], todd)
                al.append([[cert(sf - bnd + k1 - U.absp(sc), U.generators(f['G'], pc)) for nm, bnd, pc in U.pieces(-s1, -s2, X3, Z3, P3, todd)]
                           for sc, k1, k2 in ((v[3], v[4], v[5]), (v[6], v[8], v[7]))])
                de.append([[cert(sf - C, U.generators(f['G'], pc)) for nmC, C in C1.dead_chains_cut(f, base[0], base[1], todd, Mx, mn)]
                           for nm, Mx, mn, pc in D.dead_pieces(s1, s2)])
                for tauodd in (0, 1):
                    f2 = D.tau_forms(*base2, todd, tauodd)
                    sf2, u1, u2 = (D.tofl2(x, *base2, f2['fW']) for x in t[0:3])
                    de.append([[cert(sf2 - C, D.generators2(f2['G'], pc)) for nmC, C in C1.dead_chains_tau(f2, base2[0], base2[1], Mx, mn, tauodd)]
                               for nm, Mx, mn, pc in D.dead_pieces(u1, u2)])
            rec['alive'], rec['dead'] = al, de
    out[key] = rec
    print(ids, 'kp' if not hasU else ('c1' if rec['c1'] is not None else 'alive+dead'), flush=True)
with gzip.open(sys.argv[1], 'wt') as fh:
    json.dump(out, fh, sort_keys=True)
