#!/usr/bin/env python3
"""Phase 13: certificates of the 24 first-family tails (EnzymeLoadingLean/FF*.lean).
For each tail q (U class with family label 4) and each of the 16 keys: a Phase 11 multiplier certificate of (C1) on the
key (EL.ULowM.caseTG), or, on the keys where (C1) fails, the K-alive and P-alive certificates (EL.FF.caseTGA:
s_f - piece + k1 (W - 2 Pi + 1) - |k2| (2 Pi - 1) - |s_c| >= 0 on the region of EL.ULowM) and the dead chain entries
(converter/ff_dead.py for m >= 1, converter/ff_dead0.py for m = 0, with the forms Q_0, Q_{L-2}).
Inputs: the Lean data of the repository only.  The LP only proposes multipliers; Lean's kernel checks every one.
Usage: python3 -I converter/ff_search.py <repo> <out.json>"""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
repo, out = sys.argv[1], sys.argv[2]
os.environ['ELREPO'] = repo
sys.argv = [sys.argv[0], repo, '/dev/null', '0']
import ulowm_search as M, leandata, vx_search as VS, ff_dead as FD, ff_dead0 as FD0
R = leandata.Repo(repo); Ls = VS.letters(repo)
uOf = leandata.chunked(os.path.join(repo, 'EnzymeLoadingLean', 'TailData.lean'), 'uOf', 30)
ff = [(q, leandata.gd(uOf, q, 0) - 1) for q in range(2907)
      if leandata.gd(uOf, q, 0) and R.modes[leandata.gd(uOf, q, 0) - 1] == 4]
assert len(ff) == 24
def absD(d): return {k: abs(v) for k, v in d.items()}
def addD(*ps):
    r = {}
    for s, p in ps:
        for k, v in p.items(): r[k] = r.get(k, 0) + s * v
    return {k: v for k, v in r.items() if v != 0}
res = {}
for q, u in ff:
    t0 = time.time()
    ct = R.ct(q)
    t = [M.S(leandata.kpoly_sympy(p, M.b, M.c, M.W)) for p in ct]
    sf, s1, s2 = t[0], t[1], t[2]
    rows = {'ak': (t[3], t[4], t[5]), 'ap': (t[6], t[8], t[7])}
    rec = dict(u=u, mp=[], ak=[], ap=[], dead={}, dead0={})
    up = (ct[0], ct[1], ct[2])
    for ki, key in enumerate(M.CASES):
        par, g1, g2, big = key
        bd, cons = M.pieceBnd(-s1, -s2, par, g1, g2, big)
        gs = [M.D_(x) for x in cons + M.extras(par)]
        r0 = M.certify(M.D_(sf - bd), gs)
        if r0['cert'] is not None:
            rec['mp'].append([ki, r0['D'], r0['cert']]); continue
        assert g1 != g2
        for nm, (sc, k1, k2) in rows.items():
            Ed = addD((1, M.D_(k1 * (M.Wsub - 2 * M.P + 1))), (-1, M.mul(absD(M.D_(k2)), M.D_(2 * M.P - 1))))
            p = addD((1, M.D_(sf - bd)), (1, Ed), (-1, absD(M.D_(sc))))
            r1 = M.certify(p, gs)
            assert r1['cert'] is not None, (q, key, nm)
            rec[nm].append([ki, r1['D'], r1['cert']])
        certs = []
        for name, F, G, reg in FD.inequalities(Ls, up, key):
            r2 = VS.certify(F, G, 7 if reg == 'U' else 10)
            assert r2['cert'] is not None, (q, key, name)
            certs.append(dict(name=repr(name), reg=reg, **r2))
        rec['dead'][repr(key)] = certs
        if par:
            c0 = []
            for name, F, G in FD0.inequalities0(Ls, up, key):
                r3 = VS.certify(F, G, 5)
                assert r3['cert'] is not None, (q, key, name)
                c0.append(dict(name=repr(name), reg='U0', **r3))
            rec['dead0'][repr(key)] = c0
    # k1 >= 0 and q2 >= 0 coefficientwise on the region
    assert all(v >= 0 for v in M.D_(t[4]).values()) and all(v >= 0 for v in M.D_(t[8]).values())
    res[str(q)] = rec
    print(q, u, len(rec['mp']), len(rec['ak']), sum(len(v) for v in rec['dead'].values()),
          sum(len(v) for v in rec['dead0'].values()), round(time.time() - t0, 1), flush=True)
json.dump(res, open(out, 'w'))
