"""Search (LP) for the certificates of the dead condition of the 48 coupled U parts (lemma DEAD-BELLMAN):
s_f - C >= 0 for every stop tier tau and both stop branches, C = Lambda n_tau stop + E1 M - E2 m (tau >= 1) or
Lambda n_0 (M - m) + E_same M - E_other m (tau = 0).  usage: python3 explore/v222/dead_cert.py CT.pkl OUT.json.gz"""
import sys, json, gzip, pickle, time
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v221')
import uparts as U, deadparts as D
from u_cert import lp

def prove0(u, fa, fb, fc):
    out = []
    for todd in (0, 1):
        f = U.forms(fa, fb, fc, todd)
        sf, u1, u2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in u)
        if not (U.nonneg(u1) and U.nonneg(u2)):
            return None
        Lam = 1 + U.S0 + U.S1
        Es, Eo = (U.S0, U.S1) if todd else (U.S1, U.S0)
        pl = []
        for nm, Mx, mn, pc in D.dead_pieces(u1, u2):
            F = sf - D.chain0(Lam, 1 + U.N0, Es, Eo, Mx, mn)
            mult = [] if U.nonneg(F) else lp(F, U.generators(f['G'], pc))
            if mult is None:
                return None
            pl.append(mult)
        out.append(pl)
    return out

def prove1(u, fa, fb, fc):
    out = []
    for todd in (0, 1):
        for tauodd in (0, 1):
            f = D.tau_forms(fa, fb, fc, todd, tauodd)
            sf, u1, u2 = (D.tofl2(x, fa, fb, fc, f['fW']) for x in u)
            if not (U.nonneg(u1) and U.nonneg(u2)):
                return None
            pl = []
            for nm, Mx, mn, pc in D.dead_pieces(u1, u2):
                for k, st in enumerate(D.stops(Mx, mn, f['Xm1'], f['Pim1'], tauodd)):
                    F = sf - D.chain_tau(f['Lam'], f['nu'], st, D.E1, D.E2, Mx, mn)
                    mult = [] if U.nonneg(F) else lp(F, D.generators2(f['G'], pc))
                    if mult is None:
                        return None
                    pl.append(mult)
            out.append(pl)
    return out

def search(u, prove, doms):
    r = prove(u, *doms[0][1:])
    if r is not None:
        return {'dom': 0, 'cert': r}
    rs = []
    for nm, fa, fb, fc in doms[1:]:
        r2 = prove(u, fa, fb, fc)
        if r2 is None:
            return {'open': nm}
        rs.append(r2)
    return {'dom': 'split', 'cert': rs}

if __name__ == '__main__':
    t0 = time.time()
    d = pickle.load(open(sys.argv[1], 'rb'))
    Us = sorted({t[0:3] for t in d['tails']}, key=str)
    res = {}
    for u in Us:
        key = '|'.join(str(e) for e in u)
        r0 = search(u, prove0, U.subdomains())
        r1 = search(u, prove1, D.subdomains2())
        res[key] = {'tau0': r0, 'tau1': r1}
        print(r0.get('dom', r0.get('open')), r1.get('dom', r1.get('open')), round(time.time() - t0), flush=True)
    with gzip.open(sys.argv[2], 'wt') as fh:
        json.dump(res, fh, sort_keys=True)
