"""Critical word of the class that rises at tier j (exploration): threshold by bisection, then the word with the most
negative value just below it, with letter names.  Usage: ksp_risej_crit.py n0,..,nL j [frac]"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "sign", "5", "1", "1", "1"]
import numpy as np
import ksp_risej as RJ, ksp_l12class as B, ksp_l1class as A
def nm(vb, ch): return "+".join(v[0] for v in vb) + ":" + "/".join("".join(map(str, x)) for x in ch)
LETm = A.LET["mid"]
N22 = [nm(*LETm[k][1]) for k in range(len(LETm)) if len(LETm[k][1][0]) == 1 and k in B.GM]
N12 = [nm(*LETm[k][1]) for k in range(len(LETm)) if len(LETm[k][1][0]) == 2 and k in B.GM]
N11 = {kd: [nm(*LETm[k][1]) for k in range(len(LETm)) if len(LETm[k][1][0]) == 1 and LETm[k][1][0][0][0] == kd] for kd in ("C0", "C1", "FC", "X")}
NF = {kd: [nm(vb, ch) for Lt, (vb, ch) in A.LET["first"] if len(vb) == 1 and vb[0][0] == kd] for kd in ("C0", "FC", "X")}
NF2 = [nm(vb, ch) for Lt, (vb, ch) in A.LET["first"] if len(vb) == 2]
import pickle
NL = [nm(*p) for p, _ in pickle.load(open("ksp_lastcone_2.pkl", "rb"))["gen"]]
def dd(R, tags):
    keep = np.abs(R).max(axis=1) > 0; R = R[keep]; tags = [t for t, k in zip(tags, keep) if k]
    X = R / np.abs(R).max(axis=1)[:, None]
    _, idx = np.unique(np.round(X, 11), axis=0, return_index=True)
    return R[idx], [tags[i] for i in idx]
def crit(ns, Wv, j):
    L = len(ns) - 1
    cols = np.zeros((len(B.GEN2F), 9))
    for k, ents in enumerate(B.GEN2F):
        for jj, f in ents: cols[k, jj] = f(ns[L], Wv)
    R, tg = cols, [(NL[k],) for k in range(len(cols))]
    for t in range(L - 1, j, -1):
        Rs, ts = [], []
        for i, e in enumerate(B.MID22):
            Rs.append((A.mat(e, ns[t], Wv) @ R.T).T); ts += [(N22[i],) + x for x in tg]
        R, tg = dd(np.vstack(Rs), ts)
    best = (np.inf, None)
    if j == 0:
        V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in B.FIRST2]); M = V @ R.T; i, k = np.unravel_index(M.argmin(), M.shape)
        return M[i, k], (NF2[i],) + tg[k]
    for i12, e12 in enumerate(B.MID12):
        Rr, tr = dd((A.mat(e12, ns[j], Wv) @ R.T).T, [(N12[i12],) + x for x in tg])
        lev = {j - 1: (Rr, tr)}
        for t in range(j - 1, 0, -1):
            Rs, ts = [], []
            for i, e in enumerate(A.MID["C0"]):
                Rs.append((A.mat(e, ns[t], Wv) @ lev[t][0].T).T); ts += [(N11["C0"][i],) + x for x in lev[t][1]]
            lev[t - 1] = dd(np.vstack(Rs), ts)
        for s in range(1, j):
            for kind in ("C1", "FC", "X"):
                for i, e in enumerate(A.MID[kind]):
                    E = A.mat(e, ns[s], Wv)[:3]; Am = lev[s][0] @ E.T
                    hm, _ = A.h_pair(s - 1, ns, -Am[:, 1:3]); v = Am[:, 0] - hm; k = v.argmin()
                    if v[k] < best[0]: best = (v[k], ("<prefix hull>", N11[kind][i]) + lev[s][1][k])
        for kind in ("C0", "FC", "X"):
            for i, e in enumerate(A.FIRST[kind]):
                v = lev[0][0] @ A.mat(e, ns[0], Wv, 1, 9)[0]; k = v.argmin()
                if v[k] < best[0]: best = (v[k], (NF[kind][i],) + lev[0][1][k])
    return best
if __name__ == "__main__":
    ns = [int(v) for v in _a[1].split(",")]; j = int(_a[2]); RJ.L = len(ns) - 1; Ws = A.wstar(ns)
    th = RJ.thr(ns, j, Ws); v, w = crit(ns, th * (1 - 1e-3), j)
    print(f"n = {ns}, j = {j}: threshold {th:.4f} = {th / Ws:.4f} W*; critical word: " + " | ".join(w), flush=True)
