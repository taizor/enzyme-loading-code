"""Dead words of the 48 coupled tails, step 1: the 44 non-extreme U parts lie in the cone of two 'dead-proved' U parts
and e_f.  Dead-proved = every U part proved for (C1) (Proposition 106: crude, vertices, cones, direct) plus the four
extreme bad U parts 13284, 14163 and their mirrors 19944, 19098 (Proposition 109).  The dead condition
s_f >= h^D(-s_U) is a convex cone condition, and (C1) implies it (h^D <= h).
Certificate as in ksp_rise2_cert.cone_ok (coefficient test on W >= 2 kappa (a+1) - 1).  Usage: ksp_bad_cone.py"""
import sys, pickle, random, numpy as np
sys.argv = ["x"]
import ksp_fl as F
from ksp_uhull2 import evalp
from ksp_rise2_cert import cone_ok
d = pickle.load(open("ksp_uhull2.pkl", "rb")); U = [[F.CTX.from_dict(x) for x in u] for u in d["U"]]
C = pickle.load(open("ksp_rise2_cert.pkl", "rb")); badU = C["badU"]; EXT = [13284, 14163, 19944, 19098]
proved = set(range(len(U))) - set(badU) | set(EXT)
P = np.array(d["pts"], dtype=float); V = {k: np.array([evalp(e, P) for e in U[k]]) for k in range(len(U))}
pool = sorted(set(d["vert"]) | set(EXT)); pool = [k for k in pool if k in proved]
random.seed(1); extra = random.sample(sorted(proved), 300); res = {}; left = []
for k in [b for b in badU if b not in EXT]:
    best = []
    for pl in (pool, sorted(set(pool) | set(extra))):
        G = np.array([V[i] for i in pl])
        for ii in range(len(pl)):
            Dd = G[ii, 1] * G[:, 2] - G[ii, 2] * G[:, 1]
            with np.errstate(divide="ignore", invalid="ignore"):
                lam = (V[k][1] * G[:, 2] - V[k][2] * G[:, 1]) / Dd; mu = (G[ii, 1] * V[k][2] - G[ii, 2] * V[k][1])[None, :] / Dd
                nu = (V[k][0] - lam * G[ii, 0] - mu * G[:, 0]) / np.abs(V[k]).max(0)
            ok = np.isfinite(lam).all(1) & (lam >= -1e-9).all(1) & (mu >= -1e-9).all(1) & (nu >= -1e-9).all(1)
            best += [(float(nu[jj].min()), pl[ii], pl[jj]) for jj in np.nonzero(ok)[0] if jj > ii]
        best.sort(reverse=True); got = None
        for _, i, j in best[:15]:
            if cone_ok(U[k], U[i], U[j]): got = (i, j); break
        if got: break
    res[k] = got
    if not got: left.append(k)
print(f"{len(res)} non-extreme bad U parts: {len(res) - len(left)} certified in a cone, open {left}")
pickle.dump({"cert": res, "open": left}, open("ksp_bad_cone.pkl", "wb"))
