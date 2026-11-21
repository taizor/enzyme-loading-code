"""Hull of the suffix similarity set S = {(G, V)} (free start, Lemma 110): letters y -> g y + (a, b) on tiers j+1..L-1.
conv S_t = conv{(g G, g V + (a, b))} over letters and the vertices of conv S_{t-1} (linear maps preserve hulls).
Records the letter words of the hull vertices; classifies them.
Usage: ksp_shull.py nsizes kmax [seed] [all]"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import numpy as np, random, collections
from scipy.spatial import ConvexHull
import sympy as sp
import ksp_l1class as A, ksp_l12class as B
U = A.L1[0:3]
LETS = []
for k, (Lt, (vb, ch)) in enumerate(A.LET["mid"]):
    if len(vb) != 1: continue
    if len(_a) <= 4 and k not in B.GM: continue
    e = lambda si, so: sp.lambdify(A.n, sp.sympify(Lt.get((si, so), 0)).subs(A.W, 1000), "math")
    LETS.append((vb[0][0] + ":" + "/".join("".join(map(str, x)) for x in ch), e(U[1], U[1]), e(U[0], U[1]), e(U[0], U[2])))
def hull_words(ns):
    pts = [((1.0, 0.0, 0.0), "")]
    for n in ns:
        new = {}
        for (G, v1, v2), w in pts:
            for name, g, a, b in LETS:
                gg, aa, bb = g(n), a(n), b(n)
                p = (gg * G, gg * v1 + aa, gg * v2 + bb)
                key = tuple(np.round(p, 9))
                if key not in new: new[key] = (p, w + ("." if w else "") + name)
        P = np.array([v[0] for v in new.values()]); Wd = [v[1] for v in new.values()]
        try:
            H = ConvexHull(P); idx = sorted(set(H.vertices))
        except Exception:
            idx = range(len(P))
        pts = [(tuple(P[i]), Wd[i]) for i in idx]
    return pts
if __name__ == "__main__" and _a[1] != "rec":
    random.seed(int(_a[3]) if len(_a) > 3 else 1); kmax = int(_a[2]); stat = collections.Counter(); nv = []
    print("letters:", [l[0] for l in LETS])
    for _ in range(int(_a[1])):
        k = random.randint(1, kmax); ns = [random.choice([1, 1, 2, 3, 5, 9]) for _ in range(k)]
        pts = hull_words(ns); nv.append(len(pts))
        for p, w in pts:
            sig = []
            for t, nmw in enumerate(w.split(".")):
                g = [l for l in LETS if l[0] == nmw][0][1](ns[t]); sig.append(nmw)
            stat[tuple(sorted(collections.Counter(sig).items()))] += 0
            kinds = collections.Counter()
            for t, nmw in enumerate(w.split(".")):
                g = [l for l in LETS if l[0] == nmw][0][1](ns[t]); kinds["g=-(n+1)" if g == -(ns[t] + 1) else ("g=+n" if g == ns[t] else ("g=0" if g == 0 else f"g={g:+.0f}"))] += 1
            stat[tuple(sorted((k2, v) for k2, v in kinds.items() if k2 != "g=-(n+1)"))] += 1
    print("vertex counts: min", min(nv), "max", max(nv), "mean %.1f" % np.mean(nv))
    for k, v in stat.most_common(25):
        if v: print(v, k)
def check_rec(nsz=300, seed=5):
    """support of S in direction (beta, gamma) = pair recursion h_t = max_letters |g| h_{t-1}(sgn g (beta, gamma)) + gamma.(a, b),
    h_0(beta, gamma) = beta  (Lemma 77 with the identity as start); compared with the hull vertices."""
    random.seed(seed); worst = 0.0
    for _ in range(nsz):
        k = random.randint(1, 6); ns = [random.choice([1, 1, 2, 3, 5, 9]) for _ in range(k)]
        pts = np.array([p for p, _ in hull_words(ns)])
        for _ in range(5):
            be, g1, g2 = np.random.randn(3); hp, hm = be, -be
            for n in ns:
                cands_p, cands_m = [], []
                for name, g, a, b in LETS:
                    gg, aa, bb = g(n), a(n), b(n); off = g1 * aa + g2 * bb
                    cands_p.append((gg * hp if gg >= 0 else -gg * hm) + off); cands_m.append((gg * hm if gg >= 0 else -gg * hp) - off)
                hp, hm = max(cands_p), max(cands_m)
            brute = (pts @ np.array([be, g1, g2])).max(); worst = max(worst, abs(brute - hp) / max(1, abs(brute)))
    print(f"S support: pair recursion vs hull vertices, {nsz} segments x 5 directions: max relative difference {worst:.2e}")
if __name__ == "__main__" and len(_a) > 1 and _a[1] == "rec": check_rec()
