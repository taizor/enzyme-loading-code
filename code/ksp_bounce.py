"""Connected words WITH bounces (an empty middle tier: level 2 -> 1).  The empty letter maps level 2 only into the four
coordinates DQ = (K.k, K.p, P.k, P.p) of level 1 (f, e, c, p rows get nothing), so the level-1 right vectors are needed
only on DQ.  Right recursion (generator letters, dedup):
   R2[L-1] = level-2 last columns,  D[L-1] = level-1 last columns on DQ,
   R2[t-1] = single2(t) R2[t]  U  empty(t)|_DQ D[t],     D[t-1] = (single1(t) R1-rows on DQ) D[t]  U  rise(t)|_DQ R2[t].
Combined with the one-rise left part of ksp_l12class.py, this covers all connected words with at least one rise
(sign test at W*(1 +- eps)).  Usage: SIGN=1 ksp_bounce.py T nsizes [nmax] [seed]"""
import sys, os, time, random, numpy as np
import ksp_l1class as A, ksp_l12class as B
T = B.T; L = T - 1; LET = A.LET; GM = B.GM
DQ = [A.L1.index(s) for s in [(1,0,0,1,0,0), (1,0,0,0,1,0), (0,1,0,1,0,0), (0,1,0,0,1,0)]]
MID11 = [A.lam(Lt, A.L1, A.L1) for k, (Lt, (vb, ch)) in enumerate(LET["mid"]) if len(vb) == 1 and k in GM]
EMPTY = [A.lam(Lt, B.L2, A.L1) for Lt, (vb, ch) in LET["mid"] if len(vb) == 0]
def min_value(ns, Wv):
    c1 = np.zeros((len(A.GENF), 9)); c2 = np.zeros((len(B.GEN2F), 9))
    for k, ents in enumerate(A.GENF):
        for j, f in ents: c1[k, j] = f(ns[L], Wv)
    for k, ents in enumerate(B.GEN2F):
        for j, f in ents: c2[k, j] = f(ns[L], Wv)
    R2 = {L - 1: c2}; D = {L - 1: B.dedup(c1[:, DQ])}
    for t in range(L - 1, 0, -1):
        parts2 = [(A.mat(e, ns[t], Wv) @ R2[t].T).T for e in B.MID22]
        parts2 += [(A.mat(e, ns[t], Wv)[:, DQ] @ D[t].T).T for e in EMPTY]
        R2[t - 1] = B.dedup(np.vstack(parts2))
        partsD = [(A.mat(e, ns[t], Wv)[np.ix_(DQ, DQ)] @ D[t].T).T for e in MID11]
        partsD += [(A.mat(e, ns[t], Wv)[DQ, :] @ R2[t].T).T for e in B.MID12]
        D[t - 1] = B.dedup(np.vstack(partsD))
    B_R2 = R2
    worst = np.inf
    for j in range(0, L):
        if j == 0:
            V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in B.FIRST2]); worst = min(worst, (V @ R2[0].T).min()); continue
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
                for e in A.FIRST[kind]: worst = min(worst, (R[0] @ A.mat(e, ns[0], Wv, 1, 9)[0]).min())
    return worst, [len(R2[t]) for t in range(L)], [len(D[t]) for t in range(L)]
if __name__ == "__main__":
    random.seed(B.SEED); EPS = float(os.environ.get("EPS", "1e-5"))
    for _ in range(B.NSZ):
        ns = ([int(x) for x in os.environ['SIZES'].split(',')] if os.environ.get('SIZES') else [random.randint(1, B.NMAX) for _ in range(T)]); Ws = A.wstar(ns); TOL = 1e-12 * Ws ** 3; t0 = time.time()
        if os.environ.get('WABS'):
            Wl = [float(x) for x in os.environ['WABS'].split(',')]
            okw = all(min_value(ns, Wq)[0] >= -1e-12 * Wq ** 3 for Wq in Wl)
            print(f"WABS check, n = {ns}: all words >= 0 at W in {Wl}: {okw}", flush=True); continue
        hi, s2, sd = min_value(ns, Ws * (1 + EPS)); lo, _, _ = min_value(ns, Ws * (1 - EPS))
        print(f"T = {T}, n = {ns}, W* = {Ws:.6f}: all words with a rise (bounces included) >= 0 at W*(1+eps): {hi >= -TOL}; "
              f"some < 0 at W*(1-eps): {lo < -TOL}; |R2| {s2}, |D| {sd} ({time.time()-t0:.0f}s)", flush=True)
