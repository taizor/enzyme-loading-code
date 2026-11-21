"""(C1) for every U part of the class rising at L-2, except the 48 'bad' ones (exact (C1) fails numerically; they need the
coupling with the K/P rows, ksp_rise2_num.py):
 1. crude test (ksp_rise2_sym.py): 28,860 U parts;
 2. hull vertices of the remaining U parts over the sample points (recomputed without the bad ones), proved one by one by
    ksp_uvert3_sym.test_vertex (forms L-2, L-1, L as constraints on X', Z'; both parities of T);
 3. every other U part is placed in the cone of two proved U parts and e_f:  (s_f, s_U) = lam G_i + mu G_j + nu e_f,
    lam, mu, nu >= 0 by the coefficient test on the base domain W >= 2 kappa (a+1) - 1 (pairs chosen numerically; first
    among the vertices, then among the vertices plus 250 random proved U parts, in further rounds).
Writes ksp_rise2_cert.pkl {"vert": {i: (even, odd)}, "cert": {k: (i, j)} in order, "open": [...]}.
Usage: ksp_rise2_cert.py"""
import sys, pickle, collections, time, numpy as np
from scipy.spatial import ConvexHull
_a = sys.argv[:]; sys.argv = ["x"]
import ksp_fl as F, ksp_uvert3_sym as M
from ksp_uhull2 import evalp
D0 = M.D0
def det(u, v): return u[0] * v[1] - u[1] * v[0]
def cone_ok(sk, si, sj):
    Dd = det(si[1:], sj[1:]); sD = F.sgn(Dd, D0)
    if sD in (None, 0): return False
    n1 = det(sk[1:], sj[1:]); n2 = det(si[1:], sk[1:]); n3 = sk[0] * Dd - n1 * si[0] - n2 * sj[0]
    return all(F.sgn(e, D0) in (sD, 0) for e in (n1, n2, n3))
if __name__ == "__main__":
    t0 = time.time()
    d = pickle.load(open("ksp_uhull2.pkl", "rb")); U = [[F.CTX.from_dict(x) for x in u] for u in d["U"]]
    bad_t = set(pickle.load(open("ksp_rise2_num.pkl", "rb"))["bad"]); inv = {t: j for j, ts in d["tails_of"].items() for t in ts}
    badU = {inv[t] for t in bad_t}; crude = d["crude"]
    P = np.array(d["pts"], dtype=float); V = np.array([[evalp(e, P) for e in u] for u in U])
    good = [j for j in range(len(U)) if j not in badU]
    vert = set()
    for t in range(len(P)):
        ids = np.array([j for j in good if V[j, 0, t] > 1e-12 * np.abs(V[j, :, t]).max()])
        Q = V[ids, 1:, t] / V[ids, 0, t][:, None]; hull = ConvexHull(np.vstack([Q, [[0, 0]]]))
        vert |= {int(ids[v]) for v in hull.vertices if v < len(ids)}
    vert = sorted(vert); print(len(vert), "hull vertices without the bad U parts", flush=True)
    vres = {}
    for v in vert:
        if crude[v]: vres[v] = ("crude", "crude"); continue
        r = (M.test_vertex(U[v], True), M.test_vertex(U[v], False)); vres[v] = r
        print("  vertex", v, "even:", r[0], "| odd:", r[1], flush=True)
    proved = {j for j in good if crude[j]} | {v for v, r in vres.items() if r[0] and r[1]}
    todo = [j for j in good if j not in proved]; print(len(proved), "proved so far;", len(todo), "to place in cones", f"({time.time() - t0:.0f}s)", flush=True)
    cert = {}; gens = sorted(v for v in vert if v in proved)
    def pairs_for(k, pool):
        pool = np.array(pool); best = []
        Gi = V[pool]                                   # (m, 3, npts)
        for ii in range(len(pool)):
            Dd = Gi[ii, 1] * Gi[:, 2] - Gi[ii, 2] * Gi[:, 1]
            with np.errstate(divide="ignore", invalid="ignore"):
                lam = (V[k, 1] * Gi[:, 2] - V[k, 2] * Gi[:, 1]) / Dd; mu = (Gi[ii, 1] * V[k, 2] - Gi[ii, 2] * V[k, 1])[None, :] / Dd
                nu = (V[k, 0] - lam * Gi[ii, 0] - mu * Gi[:, 0]) / np.abs(V[k]).max(0)
            okp = np.isfinite(lam).all(1) & (lam >= -1e-9).all(1) & (mu >= -1e-9).all(1) & (nu >= -1e-9).all(1)
            best += [(float(nu[jj].min()), int(pool[ii]), int(pool[jj])) for jj in np.nonzero(okp)[0] if jj > ii]
        return sorted(best, reverse=True)[:10]
    import random
    for rnd in range(6):
        random.seed(rnd); extra = sorted(proved | set(cert))
        pool = gens if rnd == 0 else sorted(set(gens) | set(random.sample(extra, min(250, len(extra)))))
        left = []
        for k in todo:
            done = False
            for _, i, j in pairs_for(k, pool):
                if cone_ok(U[k], U[i], U[j]): cert[k] = (i, j); done = True; break
            if not done: left.append(k)
        print(f"round {rnd}: certified {len(todo) - len(left)}, left {len(left)} ({time.time() - t0:.0f}s)", flush=True)
        todo = left
        if not todo: break
    pickle.dump({"vert": vres, "cert": cert, "open": todo, "badU": sorted(badU)}, open("ksp_rise2_cert.pkl", "wb"))
    print("open:", len(todo), [str(U[k]) for k in todo[:3]])
