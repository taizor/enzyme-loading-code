"""Threshold of the one-rise connected words by the POSITION j of the rise (tier j carries the two-variable letter;
j = 0: two-variable first letter), relative to W*.  Left part structured (Lemmas 76-77), right part enumerated with
bitwise duplicate removal.  Usage: ksp_risepos.py T nsizes [nmax] [seed]"""
import sys, random, numpy as np
_a = sys.argv[:]; T = int(_a[1]); NSZ = int(_a[2]); NMAX = int(_a[3]) if len(_a) > 3 else 3; SEED = int(_a[4]) if len(_a) > 4 else 1
import ksp_mitm as M
A, B = M.A, M.B; L = T - 1
def min_j(ns, Wv, j):
    c2 = np.zeros((len(B.GEN2F), 9))
    for k, ents in enumerate(B.GEN2F):
        for jj, f in ents: c2[k, jj] = f(ns[L], Wv)
    R2 = M.norm(c2)
    for t in range(L - 1, j, -1): R2 = M.stack(M.bk(B.MID22, ns[t], Wv, R2))
    if j == 0:
        V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in B.FIRST2]); P = V @ R2.T; Q = np.abs(V) @ np.abs(R2.T); Q[Q == 0] = 1
        return (P / Q).min()
    worst = np.inf
    R = {j - 1: M.stack(M.bk(B.MID12, ns[j], Wv, R2))}
    for t in range(j - 1, 0, -1): R[t - 1] = M.stack(M.bk(A.MID["C0"], ns[t], Wv, R[t]))
    for s in range(1, j):
        for kind in ("C1", "FC", "X"):
            for e in A.MID[kind]:
                E = A.mat(e, ns[s], Wv)[:3]; Am = R[s] @ E.T; hm, hp = A.h_pair(s - 1, ns, -Am[:, 1:3])
                sc = np.abs(Am[:, 0]) + np.maximum(hm, hp); sc[sc == 0] = 1
                worst = min(worst, ((Am[:, 0] - hm) / sc).min())
    for kind in ("C0", "FC", "X"):
        for e in A.FIRST[kind]:
            v = A.mat(e, ns[0], Wv, 1, 9)[0]; P = R[0] @ v; Q = np.abs(R[0]) @ np.abs(v); Q[Q == 0] = 1
            worst = min(worst, (P / Q).min())
    return worst
random.seed(SEED)
for _ in range(NSZ):
    ns = [random.randint(1, NMAX) for _ in range(T)]; Ws = A.wstar(ns); out = []
    for j in range(L):
        lo, hi = 1.0, 2 * Ws
        if min_j(ns, hi, j) < -1e-9: out.append("?"); continue
        for _ in range(34):
            m = (lo + hi) / 2
            if min_j(ns, m, j) >= -1e-9: hi = m
            else: lo = m
        out.append(f"{hi / Ws:.4f}")
    print(f"T = {T}, n = {ns}, W* = {Ws:.3f}: threshold / W* by rise position j = 0..{L-1}: {out}", flush=True)
