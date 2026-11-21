"""Which generators of Lemma 112 are tight?  For each generator: min over rise letters and prefixes of the normalized
value at W = fac W*; prints the smallest ones with their labels.  Usage: ksp_risej_tight.py n0,..,nL j [fac] [k]"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "1,1", "1"]
import numpy as np, collections
import ksp_risej_dec2 as D
A, B = D.A, D.B
ns = [int(v) for v in _a[1].split(",")]; j = int(_a[2]); fac = float(_a[3]) if len(_a) > 3 else 1.0; K = int(_a[4]) if len(_a) > 4 else 12
L = len(ns) - 1; Wv = fac * A.wstar(ns)
cols = np.zeros((len(B.GEN2F), 9))
for c, ents in enumerate(B.GEN2F):
    for jj, f in ents: cols[c, jj] = f(ns[L], Wv)
D.RAW = True; Gm = D.chat(ns, Wv, j, cols); lab = list(D.LAB)
V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in D.FIRST])
for t in range(1, j):
    V = np.vstack([V @ A.mat(e, ns[t], Wv) for e in D.MID]); V = np.unique(V[np.abs(V).max(1) > 0], axis=0)
if j == 0: Lft = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in B.FIRST2])
else: Lft = np.unique(np.vstack([V @ A.mat(e, ns[j], Wv) for e in B.MID12]), axis=0)
best = np.full(len(Gm), np.inf)
for i0 in range(0, len(Gm), 2000):
    g = Gm[i0:i0 + 2000]; val = Lft @ g.T; sc = np.abs(Lft) @ np.abs(g.T); sc[sc == 0] = 1; best[i0:i0 + 2000] = (val / sc).min(0)
order = np.argsort(best); kinds = collections.Counter()
print(f"n = {ns}, j = {j}, W = {fac} W*: {len(Gm)} generators, {len(Lft)} level-2 left vectors; smallest normalized values:")
seen = set()
for i in order:
    key = (round(best[i], 9), str(lab[i])[:60])
    if key in seen: continue
    seen.add(key); print(f"  {best[i]:.3e}  {lab[i]}")
    if len(seen) >= K: break
