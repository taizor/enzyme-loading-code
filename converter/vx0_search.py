#!/usr/bin/env python3
"""Phase 12: the vertex classes at m = 0 (T = 0: tiers n0, a, b, c).  Stops: τ = 1 (letters of size a on the exact h0)
and τ = 0 ((a + 1) h0(−d) + a Pn).  Region U with S0 = S1 = 0 plus the extra last form of even T at L = 3.
Usage: python3 -I converter/vx0_search.py <repo> <out.json> u ..."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leandata, flint
import vx_search as VS

V0 = ('A', 'B', 'C', 'N0', 'Z')
C0 = flint.fmpq_mpoly_ctx.get(V0, 'lex')

def region0():
    A, B, C, N0, Z = C0.gens()
    one = C0.from_dict({(0,) * 5: 1})
    a, b, c, n0 = 1 + A, 1 + B, 1 + C, 1 + N0
    f = VS.cut_forms(a, b, c, False, n0, one, 0 * one, 0 * one, Z)
    bx = n0 * a * (b + 1) * (c + 1) + c * (2 * (a * (b + 1) + b) + 1)
    dx = (b + 1) * n0 * a
    f['G'] = f['G'] + [('Qx', Z * Z - bx * Z - (bx - dx)), ('z-bx', Z - bx), ('zz-bx', Z * (Z - bx))]
    f.update(a=a, b=b, c=c, n0=n0, z=Z, one=one)
    return f

def inequalities0(Ls, up, key):
    par, g1, g2, big = key
    assert par and g1 != g2
    sg = (1 if g1 else -1, 1 if g2 else -1)
    NONC = sorted(set(l for i, l in enumerate(Ls) if i not in (6, 7)))
    f = region0()
    one, b, c, z = f['one'], f['b'], f['c'], f['z']
    sf, s1, s2 = (VS.kpoly(p, b, c, z - 1, one) for p in up)
    absd = (-sg[0] * s1, -sg[1] * s2)
    Mx, mn = (absd[1], absd[0]) if big else (absd[0], absd[1])
    pcs = [('abs1', absd[0]), ('abs2', absd[1]), ('big', Mx - mn)]
    Pn = absd[0] if sg[0] < 0 else absd[1]
    out = []
    for it in VS.stop_items(NONC, f['a'], sg, absd, None, None, None, one):
        l = it[0]
        if len(it) == 2:
            out.append((('L2', l, None), sf - it[1], f['G'] + pcs))
        else:
            _, gabs, lin, fs = it
            for k, hv in VS.h0_items(f['n0'], fs, absd, one):
                out.append((('L2', l, k), sf - (lin + gabs * hv), f['G'] + pcs))
    for k, term in VS.h0_items(f['n0'], (-sg[0], -sg[1]), absd, one):
        out.append((('0', k), sf - ((f['a'] + 1) * term + f['a'] * Pn), f['G'] + pcs))
    return out

if __name__ == '__main__':
    repo, out = sys.argv[1], sys.argv[2]
    us = [int(x) for x in sys.argv[3:]]
    R_ = leandata.Repo(repo); Ls = VS.letters(repo)
    rest = json.load(open(os.path.join(repo, 'certs', 'ulowm_rest50.json')))
    CASES16 = [(False, True, True, True), (False, True, True, False), (False, True, False, True), (False, True, False, False),
               (False, False, True, True), (False, False, True, False), (False, False, False, True), (False, False, False, False),
               (True, True, True, True), (True, True, True, False), (True, True, False, True), (True, True, False, False),
               (True, False, True, True), (True, False, True, False), (True, False, False, True), (True, False, False, False)]
    res = json.load(open(out)) if os.path.exists(out) else {}
    for u in us:
        keys = [CASES16[i] for i, c in enumerate(rest[str(u)]['cases']) if c.get('cert') is None and CASES16[i][0]]
        rec = {}
        t0 = time.time()
        for key in keys:
            certs = []
            for name, F, G in inequalities0(Ls, R_.upart(u), key):
                r = VS.certify(F, G, 5)
                certs.append(dict(name=repr(name), reg='U0', **r))
            rec[repr(key)] = certs
            print(u, key, len(certs), 'bad', sum(1 for x in certs if x['cert'] is None),
                  [x['name'] for x in certs if x['cert'] is None][:3], round(time.time() - t0, 1), flush=True)
        res[str(u)] = rec
        json.dump(res, open(out, 'w'))
