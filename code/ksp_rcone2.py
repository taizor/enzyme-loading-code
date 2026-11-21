"""Level-2 right cone C_t = cone{ M_e ... col_L } (single-variable generator letters on tiers t+1..L-1, 33 last
generators): extreme rays by LP elimination, with their words.  Exploration.
Usage: ksp_rcone2.py n_{t+1},..,n_L W_factor(x n-product) [depth]"""
import sys, pickle, collections
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import numpy as np
from scipy.optimize import linprog
import ksp_l12class as B, ksp_l1class as A
def nm(vb, ch): return "+".join(v[0] for v in vb) + ":" + "/".join("".join(map(str, x)) for x in ch)
LETm = A.LET["mid"]
N22 = [nm(*LETm[k][1]) for k in range(len(LETm)) if len(LETm[k][1][0]) == 1 and k in B.GM]
NL = [nm(*p) for p, _ in pickle.load(open("ksp_lastcone_2.pkl", "rb"))["gen"]]
def extreme(R, tags):
    keep = np.abs(R).max(1) > 0; R = R[keep]; tags = [t for t, k in zip(tags, keep) if k]
    X = R / np.abs(R).max(1)[:, None]; _, idx = np.unique(np.round(X, 10), axis=0, return_index=True)
    X = X[idx]; tags = [tags[i] for i in idx]; alive = np.ones(len(X), bool)
    for i in range(len(X)):
        alive[i] = False; G = X[alive]
        res = linprog(np.zeros(len(G)), A_eq=G.T, b_eq=X[i], bounds=(0, None), method="highs")
        if res.status != 0: alive[i] = True
    return X[alive], [t for t, k in zip(tags, alive) if k]
if __name__ == "__main__" and _a[1] != "survey":
    ns = [int(v) for v in _a[1].split(",")]; Wv = float(_a[2]); k = len(ns) - 1
    cols = np.zeros((len(B.GEN2F), 9))
    for c, ents in enumerate(B.GEN2F):
        for jj, f in ents: cols[c, jj] = f(ns[k], Wv)
    R, tg = extreme(cols, [(NL[c],) for c in range(len(cols))]); print("cut L-1:", len(R), "extreme rays", flush=True)
    for t in range(k - 1, -1, -1):
        Rs, ts = [], []
        for i, e in enumerate(B.MID22):
            Rs.append((A.mat(e, ns[t], Wv) @ R.T).T); ts += [(N22[i],) + x for x in tg]
        R, tg = extreme(np.vstack(Rs), ts)
        kinds = collections.Counter(tuple(w.split(":")[0] for w in x[:-1]) for x in tg)
        print(f"cut L-{k - t + 1}: {len(R)} extreme rays; by suffix kinds: {dict(kinds.most_common(12))}", flush=True)
def survey(nsz, T, seed):
    import random; random.seed(seed)
    for _ in range(nsz):
        ns = [random.choice([1, 1, 2, 3, 4]) for _ in range(T)]; Wv = A.wstar(ns); k = T - 1
        cols = np.zeros((len(B.GEN2F), 9))
        for c, ents in enumerate(B.GEN2F):
            for jj, f in ents: cols[c, jj] = f(ns[k], Wv)
        R, tg = extreme(cols, [(NL[c],) for c in range(len(cols))]); out = []
        for t in range(k - 1, 0, -1):
            Rs, ts = [], []
            for i, e in enumerate(B.MID22):
                Rs.append((A.mat(e, ns[t], Wv) @ R.T).T); ts += [(N22[i],) + x for x in tg]
            R, tg = extreme(np.vstack(Rs), ts)
            nonc = collections.Counter(sum(1 for w in x[:-1] if not w.startswith("C0:")) for x in tg)
            kp = sum(1 for r in R if abs(r[8]) > 0 and np.abs(r[:6]).max() < 1e-9 * abs(r[8]))
            out.append(f"cut {t - 1}: {len(R)} rays (pure KP {kp}; non-carrier letters per word {dict(sorted(nonc.items()))})")
        print(f"n = {ns}, W = W* = {Wv:.1f}: " + "; ".join(out), flush=True)
if __name__ == "__main__" and _a[1] == "survey": survey(int(_a[2]), int(_a[3]), int(_a[4]))
