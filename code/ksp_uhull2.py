"""U parts of the class that rises at L-2: distinct (s_f, s_U) up to a positive factor, their hull vertices over sample
points of the domain W >= 2 kappa (a+1) - 1, and the status of the crude test (ksp_rise2_sym.py) for each.
Writes ksp_uhull2.pkl {"U": [dicts of the 3 polys], "tails_of": {u index: [tail indices]}, "crude": [bool],
"vert": [indices], "pts": sample points}.  Usage: ksp_uhull2.py"""
import pickle, random, collections, numpy as np
from scipy.spatial import ConvexHull
import ksp_fl as F
import ksp_rise2_sym as S
def evalp(p, P):
    d = p.to_dict()
    if not d: return np.zeros(len(P))
    E = np.array(list(d.keys()), dtype=float); C = np.array([float(x) for x in d.values()])
    return (C[None, :] * np.prod(P[:, None, :] ** E[None, :, :], axis=2)).sum(1)
if __name__ == "__main__":
    tails = F.load(); fail = pickle.load(open("ksp_rise2_sym.pkl", "rb"))["fail"]
    U = {}; tails_of = collections.defaultdict(list)
    for i, (nm, kd, r) in enumerate(tails):
        u = r[:3]
        if all(e.is_zero() for e in u): continue
        import math
        g = 0
        for e in u:
            if not e.is_zero(): g = math.gcd(g, int(e.content()))
        key = tuple(str(e / g) if not e.is_zero() else "0" for e in u)
        if key not in U: U[key] = ([e / g if not e.is_zero() else e for e in u], len(U))
        tails_of[U[key][1]].append(i)
    Ulist = [None] * len(U)
    for k, (u, j) in U.items(): Ulist[j] = u
    crude = [all("C1" not in fail.get(i, []) for i in tails_of[j]) for j in range(len(Ulist))]
    print(len(Ulist), "distinct U parts;", sum(crude), "pass the crude (C1) test", flush=True)
    random.seed(3); pts = []
    for _ in range(120):
        aa, bb, cc = (random.choice([1, 1, 2, 3, 7, 40, 300]) for _ in range(3)); k = bb * (cc + 2)
        pts.append((aa, bb, cc, (2 * k * (aa + 1) - 1) * (1 + random.expovariate(1.0) ** 2 * random.choice([0.0, 0.01, 0.3, 1, 5, 50]))))
    P = np.array(pts, dtype=float)
    V = np.array([[evalp(e, P) for e in u] for u in Ulist])          # (nU, 3, npts)
    vert = set(); nonpos = collections.Counter()
    for t in range(len(P)):
        sf = V[:, 0, t]; ok = sf > 1e-12 * np.abs(V[:, :, t]).max(1)
        nonpos[int((~ok).sum())] += 1
        Q = V[ok, 1:, t] / sf[ok, None]; ids = np.nonzero(ok)[0]
        hull = ConvexHull(np.vstack([Q, [[0, 0]]]))
        vert |= {int(ids[v]) for v in hull.vertices if v < len(ids)}
    vert = sorted(vert)
    print("U parts with s_f <= 0 at a sample point (count of points by number):", dict(nonpos))
    print(len(vert), "hull vertices over the samples;", sum(1 for v in vert if not crude[v]), "of them fail the crude test", flush=True)
    for v in vert:
        print("   ", v, "crude" if crude[v] else "FAIL", tails[tails_of[v][0]][0][0], tails[tails_of[v][0]][1], [str(e) for e in Ulist[v]] if not crude[v] else "")
    pickle.dump({"U": [[e.to_dict() for e in u] for u in Ulist], "tails_of": dict(tails_of), "crude": crude, "vert": vert, "pts": pts}, open("ksp_uhull2.pkl", "wb"))
