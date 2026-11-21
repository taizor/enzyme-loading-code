"""Exploration: threshold of the one-rise class split by the rise tier j (ksp_l12class.min_value restricted to one j).
Usage: ksp_risej.py T nsizes [nmax] [seed]"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import numpy as np, random
import ksp_l12class as B
import ksp_l1class as A
T = int(_a[1]) if _a[1] != "sign" else int(_a[2]); NSZ = int(_a[2]); NMAX = int(_a[3]) if len(_a) > 3 else 3; SEED = int(_a[4]) if len(_a) > 4 else 1
L = T - 1
def minj(ns, Wv, j):
    B.L = L
    cols = np.zeros((len(B.GEN2F), 9))
    for k, ents in enumerate(B.GEN2F):
        for jj, f in ents: cols[k, jj] = f(ns[L], Wv)
    R2 = {L - 1: cols}
    for t in range(L - 1, j, -1):
        R2[t - 1] = B.dedup(np.vstack([(A.mat(e, ns[t], Wv) @ R2[t].T).T for e in B.MID22]))
    worst = np.inf
    if j == 0:
        V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in B.FIRST2]); return (V @ R2[0].T).min()
    for e12 in B.MID12:
        R = {j - 1: B.dedup((A.mat(e12, ns[j], Wv) @ R2[j].T).T)}
        for t in range(j - 1, 0, -1):
            R[t - 1] = B.dedup(np.vstack([(A.mat(e, ns[t], Wv) @ R[t].T).T for e in A.MID["C0"]]))
        for s in range(1, j):
            for kind in ("C1", "FC", "X"):
                for e in A.MID[kind]:
                    E = A.mat(e, ns[s], Wv)[:3]; Am = R[s] @ E.T
                    hm, _ = A.h_pair(s - 1, ns, -Am[:, 1:3]); worst = min(worst, (Am[:, 0] - hm).min())
        for kind in ("C0", "FC", "X"):
            for e in A.FIRST[kind]:
                worst = min(worst, (R[0] @ A.mat(e, ns[0], Wv, 1, 9)[0]).min())
    return worst
def thr(ns, j, Ws):
    lo, hi = 1e-3, 4 * Ws
    if minj(ns, hi, j) < -1e-9 * hi ** 3: return np.inf
    if minj(ns, lo, j) >= -1e-9 * lo ** 3: return 0.0
    for _ in range(40):
        m = (lo + hi) / 2
        if minj(ns, m, j) >= -1e-9 * m ** 3: hi = m
        else: lo = m
    return hi
if __name__ == "__main__" and _a[1] != "sign":
    random.seed(SEED)
    for _ in range(NSZ):
        ns = [random.randint(1, NMAX) for _ in range(T)]; Ws = A.wstar(ns)
        r = [thr(ns, j, Ws) / Ws for j in range(L)]
        print(f"T = {T}, n = {ns}, W* = {Ws:.4f}: threshold/W* by rise tier j = 0..L-1: " + " ".join(f"{v:.4f}" for v in r), flush=True)
def signs(T_, nsz, nmax, seed, facs=(0.9, 0.95, 0.98, 1.0)):
    global L
    L = T_ - 1; random.seed(seed)
    for _ in range(nsz):
        ns = [random.randint(1, nmax) for _ in range(T_)]; Ws = A.wstar(ns); out = []
        for j in range(L - 2):
            r = [minj(ns, f * Ws, j) / (f * Ws) ** 3 for f in facs]
            out.append("j=%d:" % j + ",".join("+" if v >= -1e-12 else "-" for v in r))
        print(f"T = {T_}, n = {ns}, W* = {Ws:.3f}; sign of the min over rise-at-j words at W = {facs} x W*: " + " ".join(out), flush=True)
if __name__ == "__main__" and _a[1] == "sign":
    signs(int(_a[2]), int(_a[3]), int(_a[4]), int(_a[5]))
