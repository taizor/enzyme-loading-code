"""(explore, v2.28) certificate search for the 24 first-family tails with an open U part (lib/firstfam.py, lib/vertex.py).
usage: python3 explore/v228/first_cert.py I0 I1 OUT.json"""
import sys, json, time
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v221'); sys.path.insert(0, 'explore/v223')
import sympy as sp
import chain_cert as CC
import core_d as K, uparts as U, deadparts as D, vertex as VX, firstfam as FF

db = K.load_db()
SL = K.singles(db)
T = VX.tables(SL, db)
DEAD, H0D = FF.dead_tables(SL, db, T)
loc = {'a': U.a, 'b': U.b, 'c': U.c, 'W': K.W}
P = lambda s: tuple(sp.sympify(x, locals=loc) for x in s.split('|'))


def tolist(c):
    if isinstance(c, tuple) and c[0] == 'split':
        return ['split', c[1], [tolist(c[2][0]), tolist(c[2][1])]]
    return [list(x) for x in c]


def run(o, su, sd):
    out = {'dead': [], 'K': [], 'P': []}
    u = P(o['U'])
    for key, kind, polys, G, pcs, reg in VX.inequalities(T, u, su, sd, letters=DEAD, h0=H0D, dom=False, qx=True):
        gfn = U.generators if reg == 'U' else D.generators2
        c = CC.certify(polys[0], G, pcs[0] if pcs else None, gfn)
        if c is None:
            return None, ('dead',) + key
        c = tolist(c)
        assert VX.check_cert(polys[0], G, gfn, pcs, c, reg)
        out['dead'].append([list(map(str, key)), c])
    for nm in ('K', 'P'):
        for key, F, G, pc in FF.alive(u, P(o[nm]), su):
            c = CC.certify(F, G, pc, U.generators)
            if c is None:
                return None, (nm,) + key
            c = tolist(c)
            assert VX.check_cert(F, G, U.generators, pc, c, 'U')
            out[nm].append([list(map(str, key)), c])
    return out, None


if __name__ == '__main__':
    i0, i1, outp = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    tails = [o for o in json.load(open('research/T106_MAP.json')) if o['u_mode'] == 'open']
    su0, sd0 = U.subdomains(), D.subdomains2()
    res = {}
    t0 = time.time()
    for o in tails[i0:i1]:
        r, bad = run(o, su0[0][1:], sd0[0][1:])
        if r is not None:
            res[o['tail']] = {'domain': 'base', 'certs': {'base': r}}
        else:
            certs = {}
            for (nm, *su), (nm2, *sd) in zip(su0[1:], sd0[1:]):
                r2, bad2 = run(o, su, sd)
                if r2 is None:
                    certs = None
                    print('FAIL', nm, bad2, flush=True)
                    break
                certs[nm] = r2
            res[o['tail']] = {'domain': 'split', 'certs': certs, 'base_fail': list(map(str, bad))}
        print(len(res), res[o['tail']]['domain'], res[o['tail']]['certs'] is not None, round(time.time() - t0), flush=True)
        json.dump(res, open(outp, 'w'))
