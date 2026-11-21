"""Symbolic certificates that every U part outside the first family lies in the hull of the vertex tails (ksp_uhull.py).
For a U part (s_f, s_U) and two vertex tails i, j:   (s_f, s_U) = lam V_i + mu V_j + nu (1, 0, 0)  with
  lam = det(s_U, s_U^j)/D, mu = det(s_U^i, s_U)/D, D = det(s_U^i, s_U^j), nu = s_f - lam s_f^i - mu s_f^j.
lam, mu, nu >= 0 on the domain b, c >= 1, W >= 4b(c+2) - 1 is certified by substituting b = 1 + B, c = 1 + C,
W = 4b(c+2) - 1 + w and checking that the three numerators and D are polynomials in B, C, w whose coefficients all have
one and the same sign (a single vertex i with s_U parallel is the case mu = 0).
Candidate pairs are selected numerically at random points first.  Writes ksp_uhull_sym.pkl (key index -> (i, j)).
Usage: ksp_uhull_sym.py"""
import pickle, random, itertools, numpy as np, sympy as sp
import ksp_uhull as H
from scipy.spatial import ConvexHull
W, b, c = H.W_, H.b_, H.c_; B, C, w = sp.symbols("B C w", nonnegative=True); keys = H.keys; f = H.f
sub = {b: 1 + B, c: 1 + C}; sub[W] = (4 * b * (c + 2) - 1).subs(sub) + w
def sgn(e):
    """+1 / -1 / 0 if all coefficients of e (after the substitution) have that sign, else None"""
    p = sp.expand(e.subs(sub, simultaneous=True))
    if p == 0: return 0
    cs = sp.Poly(p, B, C, w).coeffs()
    return 1 if all(x > 0 for x in cs) else -1 if all(x < 0 for x in cs) else None
det = lambda u, v: u[0] * v[1] - u[1] * v[0]
if __name__ == "__main__":
    vert = set()
    for bb, cc, m in itertools.product([1, 2, 3, 5, 10, 40], [1, 2, 3, 5, 10, 40], [1.0, 1.2, 2.0, 5.0, 30.0, 1000.0]):
        A = np.array(f(bb, cc, m * (4 * bb * (cc + 2) - 1)), dtype=float); P = A[:, 1:3] / A[:, :1]
        vert |= {v for v in ConvexHull(np.vstack([P, [[0, 0]]])).vertices if v < len(keys)}
    vert = sorted(vert); print(len(vert), "vertex tails;", len(keys) - len(vert), "other U parts", flush=True)
    random.seed(5); pts = []
    for _ in range(60):
        bb = random.choice([1, 1, 2, 3, 7, 40, 300]); cc = random.choice([1, 1, 2, 3, 7, 40, 300]); pts.append((bb, cc, (4 * bb * (cc + 2) - 1) * (1 + random.expovariate(1.0) ** 2 * random.choice([0.0, 0.01, 1, 50]))))
    A = np.array([np.array(f(*p), dtype=float) for p in pts])          # (npts, nkeys, 3)
    pairs = [(i, j) for i in vert for j in vert if i < j]; cert = {}; fail = []
    Dn = {pr: A[:, pr[0], 1] * A[:, pr[1], 2] - A[:, pr[0], 2] * A[:, pr[1], 1] for pr in pairs}
    for k in range(len(keys)):
        if k in vert: continue
        cand = []
        for (i, j) in pairs:
            D = Dn[(i, j)]
            if np.abs(D).min() < 1e-9 * np.abs(A[:, i, 1:]).max(1).min() * 1e-6: continue
            lam = (A[:, k, 1] * A[:, j, 2] - A[:, k, 2] * A[:, j, 1]) / D; mu = (A[:, i, 1] * A[:, k, 2] - A[:, i, 2] * A[:, k, 1]) / D
            nu = A[:, k, 0] - lam * A[:, i, 0] - mu * A[:, j, 0]; tol = 1e-9
            if (lam >= -tol).all() and (mu >= -tol).all() and (nu >= -tol * A[:, k, 0]).all(): cand.append(((nu / A[:, k, 0]).min(), i, j))
        ok = False
        for _, i, j in sorted(cand, reverse=True)[:6]:
            sk, si, sj = keys[k], keys[i], keys[j]; D = det(si[1:], sj[1:]); sD = sgn(D)
            if sD in (None, 0): continue
            n1 = det(sk[1:], sj[1:]); n2 = det(si[1:], sk[1:]); n3 = sk[0] * D - n1 * si[0] - n2 * sj[0]
            if all(sgn(e) in (sD, 0) for e in (n1, n2, n3)): cert[k] = (i, j); ok = True; break
        if not ok: fail.append((k, len(cand)))
        if (k + 1) % 200 == 0: print(k + 1, "done;", len(cert), "certified,", len(fail), "open", flush=True)
    pickle.dump({"vert": vert, "cert": cert, "fail": fail}, open("ksp_uhull_sym.pkl", "wb"))
    print(f"certified {len(cert)} of {len(keys) - len(vert)}; open {len(fail)} (of which without numerical candidate pair: {sum(1 for k, n in fail if n == 0)})")
