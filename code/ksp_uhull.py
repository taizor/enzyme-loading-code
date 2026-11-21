"""Convex hull of the U parts of the tails outside the first family.  Condition (C1), s_f >= h(-s_U), is convex in
s_U/s_f, so it is enough to prove it for the vertices of the hull of the points s_U/s_f (when s_f > 0).
For a grid of (b, c, W) with W >= 4 b (c+2) - 1 (which holds above W*: W + 1 >= b(c+2) Pi, Pi >= 4), lists the tails
that are vertices somewhere.  Usage: ksp_uhull.py"""
import pickle, itertools, collections, numpy as np, sympy as sp
from scipy.spatial import ConvexHull
W_, b_, c_ = sp.symbols("W b c"); tails = pickle.load(open("ksp_alltails.pkl", "rb"))
F1 = ((("C0", "C1"), ("C0", "FC")), (("C0", "FC"), ("C0", "C1")))
uniq = {}
for rn, ln, k, r in tails:
    if k in F1 or (r[1] == 0 and r[2] == 0): continue
    uniq.setdefault((r[0], r[1], r[2]), (rn, ln, k))
keys = list(uniq); f = sp.lambdify((b_, c_, W_), [list(k) for k in keys], "numpy")
if __name__ == "__main__":
    print(len(keys), "distinct nonzero U parts outside F1"); vert = collections.Counter(); neg = 0; ng = 0
    for b, c, m in itertools.product([1, 2, 3, 5, 10, 40], [1, 2, 3, 5, 10, 40], [1.0, 1.2, 2.0, 5.0, 30.0, 1000.0]):
        Wv = m * (4 * b * (c + 2) - 1); A = np.array(f(b, c, Wv), dtype=float); ng += 1; neg += int((A[:, 0] <= 0).sum())
        P = A[:, 1:3] / A[:, :1]; h = ConvexHull(np.vstack([P, [[0, 0]]]))
        for v in h.vertices:
            if v < len(keys): vert[v] += 1
    print(ng, "grid points; U parts with s_f <= 0:", neg, "; tails that are hull vertices somewhere:", len(vert))
    for v, n in vert.most_common():
        rn, ln, k = uniq[keys[v]]; print(f"  {n:4d}/{ng}  {rn} | {ln}\n          s_f = {sp.factor(keys[v][0])};  s_U = ({sp.factor(keys[v][1])}, {sp.factor(keys[v][2])})")
    # random check: all U parts inside the hull of the 20 vertex tails found on the grid (and the origin)
    import random; random.seed(2); vi = sorted(vert); worst = 0.0; nt = 3000
    for _ in range(nt):
        b = random.choice([1, 1, 2, 3, 4, 7, 15, 60, 300]); c = random.choice([1, 1, 2, 3, 4, 7, 15, 60, 300]); Wv = (4 * b * (c + 2) - 1) * (1 + random.expovariate(1.0) ** 2 * random.choice([0.01, 1, 30]))
        A = np.array(f(b, c, Wv), dtype=float); P = A[:, 1:3] / A[:, :1]; hl = ConvexHull(np.vstack([P[vi], [[0, 0]]])); sc = np.abs(P).max()
        worst = max(worst, float((P @ hl.equations[:, :2].T + hl.equations[:, 2]).max()) / sc)
    print(f"random check: {nt} triples (b, c, W), b, c <= 300: largest violation of the hull of the 20 vertex tails, relative: {worst:.2e}")
