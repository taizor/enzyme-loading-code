"""Threshold of ALL connected words (levels 1 and 2 at every internal cut; rises by two-variable letters, falls by empty
middle tiers).  Split at the FIRST rise (tier j): left part = pure level-1 single-variable prefix (structured, Lemmas 76-77),
right part enumerated backward with deduplication:
   R1[L-1] = level-1 last columns (Lemma 79), R2[L-1] = level-2 last columns,
   R2[t-1] = single2(t) R2[t]  U  empty(t) R1[t],     R1[t-1] = single1(t) R1[t]  U  rise(t) R2[t]   (tier t middle).
Words without a rise = class A (ksp_l1class.py).  Usage: ksp_connclass.py T nsizes [nmax] [seed]"""
import sys, pickle, random, time, numpy as np, sympy as sp
import ksp_l1class as A, ksp_l12class as B
import ksp_tletters as TL
T = int(sys.argv[1]); NSZ = int(sys.argv[2]); NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 3; SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 1
L = T - 1; LET = A.LET
MID11 = [A.lam(Lt, A.L1, A.L1) for Lt, (vb, ch) in LET["mid"] if len(vb) == 1]
EMPTY21 = [A.lam(Lt, B.L2, A.L1) for Lt, (vb, ch) in LET["mid"] if len(vb) == 0]
def apply(ents_list, nv, Wv, R): return np.vstack([(A.mat(e, nv, Wv) @ R.T).T for e in ents_list]) if len(R) else np.zeros((0, 9))
def min_value(ns, Wv, stats=None):
    c1 = np.zeros((len(A.GENF), 9)); c2 = np.zeros((len(B.GEN2F), 9))
    for k, ents in enumerate(A.GENF):
        for j, f in ents: c1[k, j] = f(ns[L], Wv)
    for k, ents in enumerate(B.GEN2F):
        for j, f in ents: c2[k, j] = f(ns[L], Wv)
    R1 = {L - 1: c1}; R2 = {L - 1: c2}
    for t in range(L - 1, 0, -1):
        R2[t - 1] = B.dedup(np.vstack([apply(B.MID22, ns[t], Wv, R2[t]), apply(EMPTY21, ns[t], Wv, R1[t])]))
        R1[t - 1] = B.dedup(np.vstack([apply(MID11, ns[t], Wv, R1[t]), apply(B.MID12, ns[t], Wv, R2[t])]))
    if stats is not None: stats.append(([len(R1[t]) for t in range(L)], [len(R2[t]) for t in range(L)]))
    worst = A.min_value(ns, Wv)                       # no rise
    for j in range(0, L):
        if j == 0:
            V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in B.FIRST2]); worst = min(worst, (V @ R2[0].T).min()); continue
        R = {j - 1: B.dedup(apply(B.MID12, ns[j], Wv, R2[j]))}
        for t in range(j - 1, 0, -1): R[t - 1] = B.dedup(apply(A.MID["C0"], ns[t], Wv, R[t]))
        for s in range(1, j):
            for kind in ("C1", "FC", "X"):
                for e in A.MID[kind]:
                    E = A.mat(e, ns[s], Wv)[:3]; Am = R[s] @ E.T
                    hm, _ = A.h_pair(s - 1, ns, -Am[:, 1:3]); worst = min(worst, (Am[:, 0] - hm).min())
        for kind in ("C0", "FC", "X"):
            for e in A.FIRST[kind]: worst = min(worst, (R[0] @ A.mat(e, ns[0], Wv, 1, 9)[0]).min())
    return worst
if __name__ == "__main__":
    random.seed(SEED)
    for _ in range(NSZ):
        ns = [random.randint(1, NMAX) for _ in range(T)]; Ws = A.wstar(ns); t0 = time.time(); st = []
        hi_ok = min_value(ns, Ws * (1 + 1e-6), st) >= -1e-9 * Ws ** 3
        lo_neg = min_value(ns, Ws * (1 - 1e-6)) < -1e-9 * Ws ** 3
        print(f"T = {T}, n = {ns}, W* = {Ws:.6f}: all connected words >= 0 at W*(1+1e-6): {hi_ok}; some < 0 at W*(1-1e-6): {lo_neg}; "
              f"right-vector counts R1 {st[0][0]}, R2 {st[0][1]} ({time.time()-t0:.0f}s)", flush=True)
