"""Search for the certificates of the 48 coupled tails (LP only as a search; every multiplier is checked exactly):
 DEAD  s_f - (X' - 1 - [T odd]) max(u_1, u_2) >= 0  (dead words, lemma DEAD-BELLMAN), 2 pieces (which component is larger);
 ALIVE s_f - h_T(-s_U) + E - |s_c| >= 0 and E >= 0, E = k_1 (W - m - 1) - |k_2| (m + 1), m = 2 Pi' - 2, for the K row
       (s_c, k_1, k_2) and the mirrored P row (p, q_2, q_1); h_T by the 8 pieces of lib/uparts.
usage: python3 explore/v222/coupled_cert.py CT.pkl OUT.json.gz   (from review/)"""
import sys, json, gzip, pickle, time
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v221')
import uparts as U, deadparts as D
from u_cert import lp

def dead_pieces(u1, u2, Xp, todd):
    out = []
    for big in (0, 1):
        Mx, mn = (u1, u2) if big == 0 else (u2, u1)
        out.append((f'dead{big}', (Xp - 1 - todd) * Mx, [Mx - mn]))
    return out

def prove_tail(t, fa, fb, fc):
    cert = {'dead': [], 'K': [], 'P': [], 'EK': [], 'EP': []}
    for todd in (0, 1):
        f = U.forms(fa, fb, fc, todd)
        v = [U.tofl(x, fa, fb, fc, f['fW']) for x in t]
        sf, u1, u2 = v[0:3]
        if not (U.nonneg(u1) and U.nonneg(u2)):
            return None, 'U row not >= 0'
        pl = []
        for nm, bnd, pc in dead_pieces(u1, u2, f['Xp'], todd):
            F = sf - bnd
            mult = [] if U.nonneg(F) else lp(F, U.generators(f['G'], pc))
            if mult is None:
                return None, f'dead {todd} {nm}'
            pl.append(mult)
        cert['dead'].append(pl)
        mbar = 2 * f['Pp'] - 2
        for row, (sc, k1, k2) in (('K', (v[3], v[4], v[5])), ('P', (v[6], v[8], v[7]))):
            if not U.nonneg(k1):
                return None, f'{row} lead not >= 0'
            E = D.alive_E(k1, U.absp(k2), f['fW'], f['Pp'])
            me = [] if U.nonneg(E) else lp(E, U.generators(f['G'], []))
            if me is None:
                return None, f'E{row} {todd}'
            cert['E' + row].append(me)
            pl = []
            for nm, bnd, pc in U.pieces(-u1, -u2, f['Xp'], f['Zp'], f['Pp'], todd):
                F = sf - bnd + E - U.absp(sc)
                mult = [] if U.nonneg(F) else lp(F, U.generators(f['G'], pc))
                if mult is None:
                    return None, f'{row} {todd} {nm}'
                pl.append(mult)
            cert[row].append(pl)
    return cert, 'ok'

if __name__ == '__main__':
    t0 = time.time()
    d = pickle.load(open(sys.argv[1], 'rb'))
    res = {}
    for t, paths in sorted(d['tails'].items(), key=lambda x: str(x[0])):
        key = '|'.join(str(e) for e in t)
        r, why = prove_tail(t, 1 + U.A, 1 + U.B, 1 + U.C)
        if r is None:
            rs = []
            for nm, fa, fb, fc in U.subdomains()[1:]:
                r2, why2 = prove_tail(t, fa, fb, fc)
                if r2 is None:
                    rs = None; why = f'split {nm}: {why2}'; break
                rs.append(r2)
            res[key] = {'dom': 'split', 'cert': rs} if rs else {'open': why}
        else:
            res[key] = {'dom': 0, 'cert': r}
        print(paths[0], 'base' if res[key].get('dom') == 0 else res[key].get('dom', res[key].get('open')), round(time.time() - t0), flush=True)
    with gzip.open(sys.argv[2], 'wt') as fh:
        json.dump(res, fh, sort_keys=True)
