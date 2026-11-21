"""Threshold of the class of connected words with ONE rise: level 1 on tiers 0..j-1 (single-variable letters), a
two-variable letter on tier j (level 1 -> 2; j = 0: a two-variable first letter), single-variable letters at level 2 on
tiers j+1..L-1, and a two-variable last letter (level-2 generators of Lemma 79).  Left part as in ksp_l1class.py
(entries/killers + carriers, Lemma 77 support function); right part enumerated (deduplicated).
Usage: ksp_l12class.py T nsizes [nmax] [seed]"""
import sys, pickle, random, numpy as np, sympy as sp
import ksp_l1class as A
import ksp_tletters as TL
T = int(sys.argv[1]); NSZ = int(sys.argv[2]); NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 3; SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 1
L = T - 1; W, n = sp.symbols("W n"); LET = A.LET; L1 = A.L1
import os; SIGN = bool(os.environ.get("SIGN"))
RP = [(1,0,1), (0,1,1), (1,1,0)]; L2 = [lp + r for lp in RP for r in RP]
ST2 = [st for st in TL.STATES if st[0] + st[1] + st[2] == 2]
GEN2 = [c for _, c in pickle.load(open("ksp_lastcone_2.pkl", "rb"))["gen"]]
GEN2F = [[(L2.index(ST2[j]), sp.lambdify((n, W), e, "math")) for j, e in c.items()] for c in GEN2]
GM = set(pickle.load(open("ksp_tgens_mid.pkl", "rb")))      # Lemma 70: generator letters suffice (multilinearity)
MID22 = [A.lam(Lt, L2, L2) for k, (Lt, (vb, ch)) in enumerate(LET["mid"]) if len(vb) == 1 and k in GM]
MID12 = [A.lam(Lt, L1, L2) for k, (Lt, (vb, ch)) in enumerate(LET["mid"]) if len(vb) == 2 and k in GM]
FIRST2 = [A.lam(Lt, [TL.INIT], L2) for Lt, (vb, ch) in LET["first"] if len(vb) == 2]
def dedup(R):
    R = R[np.abs(R).max(axis=1) > 0]
    X = R / np.abs(R).max(axis=1)[:, None]
    _, idx = np.unique(np.round(X, 11), axis=0, return_index=True)
    return R[idx]
def min_value(ns, Wv, jmin=0):
    cols = np.zeros((len(GEN2F), 9))
    for k, ents in enumerate(GEN2F):
        for j, f in ents: cols[k, j] = f(ns[L], Wv)
    R2 = {L - 1: cols}
    for t in range(L - 1, 0, -1):
        R2[t - 1] = dedup(np.vstack([(A.mat(e, ns[t], Wv) @ R2[t].T).T for e in MID22]))
    worst = np.inf
    for j in range(max(jmin, 0), L):
        if j == 0:
            V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in FIRST2]); worst = min(worst, (V @ R2[0].T).min()); continue
        for e12 in MID12:                                   # streamed: one rise letter at a time
            R = {j - 1: dedup((A.mat(e12, ns[j], Wv) @ R2[j].T).T)}
            for t in range(j - 1, 0, -1):
                R[t - 1] = dedup(np.vstack([(A.mat(e, ns[t], Wv) @ R[t].T).T for e in A.MID["C0"]]))
            for s in range(1, j):
                for kind in ("C1", "FC", "X"):
                    for e in A.MID[kind]:
                        E = A.mat(e, ns[s], Wv)[:3]; Am = R[s] @ E.T
                        hm, _ = A.h_pair(s - 1, ns, -Am[:, 1:3]); worst = min(worst, (Am[:, 0] - hm).min())
            for kind in ("C0", "FC", "X"):
                for e in A.FIRST[kind]:
                    worst = min(worst, (R[0] @ A.mat(e, ns[0], Wv, 1, 9)[0]).min())
    return worst
if __name__ == "__main__":
    random.seed(SEED)
    for _ in range(NSZ):
        ns = [random.randint(1, NMAX) for _ in range(T)]; Ws = A.wstar(ns)
        if SIGN:
            import time; t0 = time.time()
            EPS = float(os.environ.get("EPS", "1e-5")); TOL = 1e-12 * Ws ** 3
            a = min_value(ns, Ws * (1 + EPS)) >= -TOL; b = min_value(ns, Ws * (1 - EPS)) < -TOL
            print(f"T = {T}, n = {ns}, W* = {Ws:.6f}: one-rise words all >= 0 at W*(1+eps): {a}; some < 0 at W*(1-eps): {b} (eps {EPS}) ({time.time()-t0:.0f}s)", flush=True); continue
        lo, hi = 1.0, 4 * Ws
        if min_value(ns, hi) < -1e-9 * hi ** 3: print(ns, "negative even at 4 W*"); continue
        for _ in range(50):
            m = (lo + hi) / 2
            if min_value(ns, m) >= -1e-9 * m ** 3: hi = m
            else: lo = m
        print(f"T = {T}, n = {ns}: one-rise class threshold {hi:.6f}, W* = {Ws:.6f}, ratio {hi / Ws:.8f}", flush=True)
