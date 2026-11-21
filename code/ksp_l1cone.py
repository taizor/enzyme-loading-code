"""Level-1 cone of single-variable prefixes (9 coordinates U, K, P rows): extreme rays tier by tier (float LP pruning) and
the letters that occur in extreme words.  W = factor * W*(full random path containing the prefix).
Usage: ksp_l1cone.py ntrials [seed] [factor]"""
import sys, pickle, random, collections, numpy as np, sympy as sp
from scipy.optimize import linprog
import ksp_tletters as TL
from ksp_rule import all_forms
NT = int(sys.argv[1]); SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1; FAC = float(sys.argv[3]) if len(sys.argv) > 3 else 1.0
LET = pickle.load(open("ksp_vletters.pkl", "rb")); IDX = {s: i for i, s in enumerate(TL.STATES)}
W, n = sp.symbols("W n")
L1 = [(0,0,1,0,0,1), (0,0,1,1,0,0), (0,0,1,0,1,0), (1,0,0,0,0,1), (1,0,0,1,0,0), (1,0,0,0,1,0), (0,1,0,0,0,1), (0,1,0,1,0,0), (0,1,0,0,1,0)]
def nm(vb, ch): return vb[0][0] + ":" + "/".join("".join(map(str, c)) for c in ch)
MID = []
for Lt, (vb, ch) in LET["mid"]:
    if len(vb) != 1: continue
    ents = [(L1.index(si), L1.index(so), sp.lambdify((n, W), e, "math")) for (si, so), e in Lt.items() if si in L1 and so in L1]
    MID.append((nm(vb, ch), ents))
FIRST = []
for Lt, (vb, ch) in LET["first"]:
    if len(vb) != 1: continue
    ents = [(L1.index(so), sp.lambdify((n, W), e, "math")) for (si, so), e in Lt.items() if si == TL.INIT and so in L1]
    if ents: FIRST.append((nm(vb, ch), ents))
def prune(V, tol=1e-9):
    X = V / np.linalg.norm(V, axis=1)[:, None]
    _, first = np.unique(np.round(X, 9), axis=0, return_index=True); ids = np.sort(first); X = X[ids]
    keep = np.ones(len(X), bool)
    for k in range(len(X)):
        o = np.where(keep)[0]; o = o[o != k]
        if len(o) == 0: continue
        r = linprog(np.zeros(len(o)), A_eq=X[o].T, b_eq=X[k], bounds=(0, None), method="highs")
        if r.status == 0 and np.abs(X[o].T @ r.x - X[k]).max() < tol: keep[k] = False
    return ids[keep]
def wstar(ns):
    r = []
    for b, d in all_forms([sp.Integer(x) for x in ns]):
        b, d = float(b), float(d); p, q = 2 - b, 1 - 2 * b + d; r.append((-p + (p * p - 4 * q) ** 0.5) / 2)
    return max(r)
if __name__ == "__main__":
    random.seed(SEED); st = collections.Counter(); mids = collections.Counter(); words = collections.Counter(); sizes = []; split = collections.Counter(); bad = []
    for _ in range(NT):
        m = random.randint(2, 6); ns = [random.randint(1, random.choice([2, 4, 8])) for _ in range(m + 2)]; Wv = FAC * wstar(ns)
        V = []; P = []
        for name, ents in FIRST:
            v = np.zeros(9)
            for j, f in ents: v[j] = f(ns[0], Wv)
            V.append(v); P.append((name,))
        V = np.array(V)
        for t in range(1, m):
            C = []; Q = []
            for name, ents in MID:
                M = np.zeros((9, 9))
                for i, j, f in ents: M[i, j] = f(ns[t], Wv)
                for v, p in zip(V, P):
                    u = v @ M
                    if np.abs(u).max() > 0: C.append(u); Q.append(p + (name,))
            C = np.array(C); keep = prune(C); V = C[keep]; P = [Q[k] for k in keep]
        sizes.append(len(V))
        RED = {"C0:10/01", "C0:10/00", "C1:01/10", "FC:00/10", "X:00/10", "X:01/10"}; RF = {"C0:1/0", "FC:0/1", "X:1/0", "X:0/1"}
        for p in P:
            last = max([i for i in range(1, len(p)) if not p[i].startswith("C0")], default=0)
            if last == 0: split["no middle entry/kill"] += 1
            else:
                okp = p[0] in RF and all(x in RED for x in p[1:last])
                if not okp:      # tie test: is the prefix's y equal to the y of a reduced word?
                    def yof(word):
                        v = np.zeros(9)
                        for j, f in dict(FIRST)[word[0]]: v[j] = f(ns[0], Wv)
                        for t, x in enumerate(word[1:], 1):
                            M = np.zeros((9, 9))
                            for i, j, f in dict(MID)[x]: M[i, j] = f(ns[t], Wv)
                            v = v @ M
                        return np.round(v[1:3] / v[0], 7)
                    import itertools
                    target = yof(p[:last])
                    pts = np.array([yof((w0,) + w) for w0 in RF for w in itertools.product(sorted(RED), repeat=last - 1)])
                    r = linprog(np.zeros(len(pts)), A_eq=np.vstack([pts.T, np.ones(len(pts))]), b_eq=np.append(target, 1), bounds=(0, None), method="highs")
                    hit = r.status == 0
                    if hit: split["prefix y inside the hull of reduced words (float pruning kept a non-extreme ray)"] += 1; continue
                split["prefix reduced" if okp else "prefix NOT reduced"] += 1
                if not okp and len(bad) < 6: bad.append(p)
            st[p[0]] += 1
            for x in p[1:]: mids[x] += 1
            words[tuple(sorted(x for x in p[1:] if x not in ("C0:10/01", "C0:10/00")))] += 1
    print("cone sizes", sizes); print("split at the last non-carrier letter:", dict(split)); print(bad)
    dist = collections.Counter()
    for k, v in words.items(): dist[len(k)] += v
    print("number of non-A/B middle letters per extreme word:", dict(sorted(dist.items())))
    print("first letters:", dict(st)); print("middle letters:", sorted(mids.items(), key=lambda kv: -kv[1]))
    print("non-A/B middle multisets:", sorted(words.items(), key=lambda kv: -kv[1])[:25])
