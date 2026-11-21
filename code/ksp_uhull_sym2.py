"""Second pass for the U parts left open by ksp_uhull_sym.py: the two generators may be ANY already certified U part
(vertex tails and the U parts certified in the first pass), not only vertex tails.  Same coefficient test.
Iterates: newly certified parts become generators.  Updates ksp_uhull_sym.pkl (key 'cert2').  Usage: ksp_uhull_sym2.py"""
import pickle, random, numpy as np, sympy as sp
import ksp_uhull as H
from ksp_uhull_sym import sgn, det
keys = H.keys; f = H.f
if __name__ == "__main__":
    d = pickle.load(open("ksp_uhull_sym.pkl", "rb")); gens = sorted(set(d["vert"]) | set(d["cert"]) | set(d.get("cert2", {}))); todo = [k for k, n in d["fail"] if k not in d.get("cert2", {})]
    random.seed(6); pts = []
    for _ in range(80):
        bb = random.choice([1, 1, 2, 3, 5, 7, 12, 40, 300]); cc = random.choice([1, 1, 2, 3, 7, 40, 300]); pts.append((bb, cc, (4 * bb * (cc + 2) - 1) * (1 + random.expovariate(1.0) ** 2 * random.choice([0.0, 0.01, 1, 50, 3000]))))
    A = np.array([np.array(f(*p), dtype=float) for p in pts]); cert2 = dict(d.get("cert2", {})); progress = True
    while progress and todo:
        progress = False; gs = list(gens); G = A[:, gs, :]                      # (npts, ng, 3)
        for k in list(todo):
            sk = A[:, k, :]; cand = []
            for a, i in enumerate(gs):
                D = G[:, a, 1][:, None] * G[:, :, 2] - G[:, a, 2][:, None] * G[:, :, 1]
                with np.errstate(divide="ignore", invalid="ignore"):
                    lam = (sk[:, 1][:, None] * G[:, :, 2] - sk[:, 2][:, None] * G[:, :, 1]) / D; mu = (G[:, a, 1] * sk[:, 2] - G[:, a, 2] * sk[:, 1])[:, None] / D
                    nu = (sk[:, 0][:, None] - lam * G[:, a, 0][:, None] - mu * G[:, :, 0]) / sk[:, 0][:, None]
                good = np.isfinite(lam).all(0) & (lam >= -1e-9).all(0) & (mu >= -1e-9).all(0) & (nu >= -1e-9).all(0)
                for bj in np.nonzero(good)[0]:
                    if bj > a: cand.append((float(nu[:, bj].min()), i, gs[bj]))
            ok = False
            for _, i, j in sorted(cand, reverse=True)[:12]:
                s_k, si, sj = keys[k], keys[i], keys[j]; D = det(si[1:], sj[1:]); sD = sgn(D)
                if sD in (None, 0): continue
                n1 = det(s_k[1:], sj[1:]); n2 = det(si[1:], s_k[1:]); n3 = s_k[0] * D - n1 * si[0] - n2 * sj[0]
                if all(sgn(e) in (sD, 0) for e in (n1, n2, n3)): cert2[k] = (i, j); ok = True; break
            print(k, "candidates", len(cand), "certified" if ok else "open", flush=True)
            if ok: todo.remove(k); gens.append(k); progress = True
    d["cert2"] = cert2; d["open2"] = todo; pickle.dump(d, open("ksp_uhull_sym.pkl", "wb"))
    print(f"second pass: certified {len(cert2)}, still open {len(todo)}")
