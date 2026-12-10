"""(explore, v2.28) certificate search for the 32 vertex-type U parts (lib/vertex.py); LP only as a search, every
certificate is checked exactly here and again by verifiers/verify_vertex.py.
usage: python3 explore/v228/vertex_cert.py I0 I1 OUT.json   (parts I0 <= i < I1 in the order of research/S88_RESIDUE.json)"""
import sys, json, time
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v221'); sys.path.insert(0, 'explore/v223')
import sympy as sp
import chain_cert as CC
import core_d as K, uparts as U, deadparts as D, vertex as VX

db = K.load_db()
T = VX.tables(K.singles(db), db)
loc = {'a': U.a, 'b': U.b, 'c': U.c, 'W': K.W}


def tolist(c):
    if c is None:
        return None
    if isinstance(c, tuple) and c[0] == 'split':
        return ['split', c[1], [tolist(c[2][0]), tolist(c[2][1])]]
    return [list(x) for x in c]


def run_domain(u, su, sd):
    out = []
    for key, kind, polys, G, pcs, reg in VX.inequalities(T, u, su, sd):
        gfn = U.generators if reg == 'U' else D.generators2
        pc = pcs[0] if pcs else None
        got = None
        for alt, F in enumerate(polys):
            c = CC.certify(F, G, pc, gfn)
            if c is not None:
                c = tolist(c)
                assert VX.check_cert(F, G, gfn, pcs, c, reg)
                got = (alt, c)
                break
        if got is None:
            return None, key
        out.append([list(map(str, key)), got[0], got[1]])
    return out, None


if __name__ == '__main__':
    i0, i1, outp = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    parts = [p for p in json.load(open('research/S88_RESIDUE.json'))['parts'] if 'first family' not in p['status']]
    subs_u, subs_d = U.subdomains(), D.subdomains2()
    res = {}
    t0 = time.time()
    for p in parts[i0:i1]:
        u = tuple(sp.sympify(x, locals=loc) for x in p['tail'].split('|'))
        r, bad = run_domain(u, subs_u[0][1:], subs_d[0][1:])
        if r is not None:
            res[p['tail']] = {'domain': 'base', 'certs': {'base': r}}
        else:
            certs = {}
            for (nm, *su), (nm2, *sd) in zip(subs_u[1:], subs_d[1:]):
                r2, bad2 = run_domain(u, su, sd)
                if r2 is None:
                    certs = None
                    print('FAIL', nm, bad2, flush=True)
                    break
                certs[nm] = r2
            res[p['tail']] = {'domain': 'split', 'certs': certs, 'base_fail': list(map(str, bad))}
        print(len(res), res[p['tail']]['domain'], res[p['tail']]['certs'] is not None, round(time.time() - t0), flush=True)
        json.dump(res, open(outp, 'w'))
