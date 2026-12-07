"""exploration v2.25: Lemma S138 (c) on the region (W >= 4 n_0 + 1, W >= X + Z + 1 at the cut L - 1), certificates"""
import sys, json, gzip
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v221')
import uparts as U, cut1 as C1
from u_cert import lp
base = (1 + U.A, 1 + U.B, 1 + U.C)
out = []
for todd in (0, 1):
    f = U.forms(*base, todd)
    _, (X3, Z3, P3) = C1.levels(f, base[0], base[1], todd)
    r = []
    for F in (f['fW'] - 4 * f['n0'] - 1, f['fW'] - X3 - Z3 - 1):
        m = [] if U.nonneg(F) else lp(F, U.generators(f['G'], []))
        print(todd, m is not None, len(m or []))
        r.append(m)
    out.append(r)
json.dump(out, open('/tmp/w25/s139/cut.json', 'w'))
