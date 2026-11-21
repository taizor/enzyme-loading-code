"""Tails with the kinds of the first family (C0+C1 x C0+FC and mirror): symbolic certificates that
   r = lam G + q,   G in {II, S II, II', S II'},  lam = r_i/G_i >= 0 for some coordinate i (or lam = 0),
where q satisfies the decoupled criterion on the domain b, c >= 1, W >= 4b(c+2) - 1:
  (C1) the U part of q lies in the cone of two certified U parts (ksp_uhull_sym.pkl) and e_f,
  (C2)/(C3) the four inequalities of Proposition 98 for the K part and the P part of q.
Candidates are preselected numerically; all conditions are then certified by the coefficient test.
Usage: ksp_f1_sym.py"""
import pickle, random, collections, numpy as np, sympy as sp
import ksp_uhull as H
from ksp_uhull_sym import sgn, det
from ksp_c2_sym import kap, Dn, TH
W, b, c = H.W_, H.b_, H.c_; perm = [0, 2, 1, 6, 8, 7, 3, 5, 4]; mirror = lambda v: [v[p] for p in perm]
def kp_ok(sc, k1, k2):
    if sc == 0 and k1 == 0 and k2 == 0: return True
    if sgn(k1) not in (0, 1): return False
    return all(sgn(k1 * Dn - s2 * TH * k2 - s3 * kap * sc) in (0, 1) for s2 in ((1, -1) if k2 != 0 else (1,)) for s3 in ((1, -1) if sc != 0 else (1,)))
if __name__ == "__main__":
    tails = pickle.load(open("ksp_alltails.pkl", "rb")); II = [sp.expand(e) for e in pickle.load(open("ksp_tail_II.pkl", "rb"))]; IIp = [sp.expand(e) for e in pickle.load(open("ksp_tail_IIp.pkl", "rb"))]
    GEN = {"II": II, "S II": mirror(II), "II'": IIp, "S II'": mirror(IIp)}
    d = pickle.load(open("ksp_uhull_sym.pkl", "rb")); ug = sorted(set(d["vert"]) | set(d["cert"]) | set(d["cert2"])); keys = H.keys
    f1 = {}
    for rn, ln, k, r in tails:
        if k in H.F1 and any(e != 0 for e in r): f1.setdefault(tuple(r), (rn, ln))
    print(len(f1), "distinct nonzero tails with the kinds of F1", flush=True)
    random.seed(8); pts = []
    for _ in range(40):
        bb = random.choice([1, 1, 2, 3, 7, 40, 300]); cc = random.choice([1, 1, 2, 3, 7, 40, 300]); pts.append((bb, cc, (4 * bb * (cc + 2) - 1) * (1 + random.expovariate(1.0) ** 2 * random.choice([0.0, 0.01, 1, 50]))))
    UG = np.array([np.array(H.f(*p), dtype=float)[ug] for p in pts])                 # (npts, ng, 3)
    num = lambda v: np.array([[float(sp.sympify(e).subs({b: p[0], c: p[1], W: p[2]})) for e in v] for p in pts])
    kn, dn, thn = [np.array([float(e.subs({b: p[0], c: p[1], W: p[2]})) for p in pts]) for e in (kap, Dn, TH)]
    def num_kp(q, i0):
        sc, k1, k2 = q[:, i0[0]], q[:, i0[1]], q[:, i0[2]]; s = np.abs(k1).max() + 1e-300
        return (k1 >= -1e-9 * s).all() and (k1 * dn - thn * np.abs(k2) - kn * np.abs(sc) >= -1e-9 * np.abs(k1 * dn)).all()
    def u_pairs(q):
        out = []
        for a in range(len(ug)):
            D = UG[:, a, 1][:, None] * UG[:, :, 2] - UG[:, a, 2][:, None] * UG[:, :, 1]
            with np.errstate(divide="ignore", invalid="ignore"):
                lam = (q[:, 1][:, None] * UG[:, :, 2] - q[:, 2][:, None] * UG[:, :, 1]) / D; mu = (UG[:, a, 1] * q[:, 2] - UG[:, a, 2] * q[:, 1])[:, None] / D
                nu = (q[:, 0][:, None] - lam * UG[:, a, 0][:, None] - mu * UG[:, :, 0]) / (np.abs(q[:, 0])[:, None] + 1e-300)
            good = np.isfinite(lam).all(0) & (lam >= -1e-9).all(0) & (mu >= -1e-9).all(0) & (nu >= -1e-9).all(0)
            out += [(float(nu[:, j].min()), ug[a], ug[j]) for j in np.nonzero(good)[0] if j > a]
        return sorted(out, reverse=True)[:8]
    def u_ok(q, qn):
        if q[1] == 0 and q[2] == 0: return sgn(q[0]) in (0, 1)
        for _, i, j in u_pairs(qn):
            si, sj = keys[i], keys[j]; D = det(si[1:], sj[1:]); sD = sgn(D)
            if sD in (None, 0): continue
            n1 = det(q[1:3], sj[1:]); n2 = det(si[1:], q[1:3]); n3 = q[0] * D - n1 * si[0] - n2 * sj[0]
            if all(sgn(e) in (sD, 0) for e in (n1, n2, n3)): return (i, j)
        return None
    Gn = {g: num(v) for g, v in GEN.items()}; res = collections.Counter(); cert = {}; openl = []
    for n, (r, who) in enumerate(f1.items()):
        rn_ = num(r); cands = [("0", None, None)]
        for g, v in GEN.items():
            for i in range(9):
                if v[i] != 0 and r[i] != 0: cands.append((g, i, None))
        done = None
        for g, i, _ in cands:
            if g == "0": qn = rn_; q = list(r)
            else:
                lam = rn_[:, i] / Gn[g][:, i]
                if (lam < -1e-12).any(): continue
                qn = rn_ - lam[:, None] * Gn[g]; sG = sgn(GEN[g][i])
                if sG not in (1, -1) or sgn(r[i]) not in (sG, 0): continue
                q = [sp.expand(sG * (GEN[g][i] * r[m] - r[i] * GEN[g][m])) for m in range(9)]; qn = qn * np.abs(Gn[g][:, i])[:, None]
            if not (num_kp(qn, (3, 4, 5)) and num_kp(qn, (6, 8, 7))): continue
            if not (kp_ok(q[3], q[4], q[5]) and kp_ok(q[6], q[8], q[7])): continue
            u = u_ok(q, qn)
            if u: done = (g, i, u); break
        if done: cert[r] = done; res[done[0]] += 1
        else: openl.append(who)
        print(n + 1, who, "->", done if done else "OPEN", flush=True)
    pickle.dump({"cert": cert, "open": openl}, open("ksp_f1_sym.pkl", "wb"))
    print("certified by generator:", dict(res), "; open:", len(openl))
    for w in openl: print("   OPEN", w)
