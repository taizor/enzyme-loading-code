"""Lemma 152 / observation: the one-sided conditions (B_L), (B_R) for bounces.
The empty letter maps level-2 coordinates 0,1,3,4 (K.k, K.p, P.k, P.p) to level-1 coordinates 4,5,7,8 with weight 1.
(B_L): every level-2 left vector (closed and open start, every cut) has l[0] >= |l[1]| and l[4] >= |l[3]|.
(B_R): every level-1 right vector (every cut, all suffixes incl. later rises and bounces) has r[4] >= |r[5]|, r[8] >= |r[7]|.
Generator letters (Lemma 70, Lemma 79), bitwise duplicate removal only.  Prints the largest |off-diagonal|/diagonal.
Usage: ksp_bounce_dom.py n0,..,nL [n0,..,nL ...]   (env FS = comma list of W/W* multipliers, default 0.5,1,10)"""
import sys, os, numpy as np
_A = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_mitm as M
A, B = M.A, M.B
sys.argv = _A

def sets(ns, Wv):
    L = len(ns) - 1
    c1 = np.zeros((len(A.GENF), 9)); c2 = np.zeros((len(B.GEN2F), 9))
    for k, ents in enumerate(A.GENF):
        for j, g in ents: c1[k, j] = g(ns[L], Wv)
    for k, ents in enumerate(B.GEN2F):
        for j, g in ents: c2[k, j] = g(ns[L], Wv)
    R1, R2 = M.norm(c1), M.norm(c2); allR = []
    for t in range(L - 1, 0, -1):
        allR.append(R1)
        R1, R2 = (M.stack(M.bk(M.MID11, ns[t], Wv, R1) + M.bk(B.MID12, ns[t], Wv, R2)),
                  M.stack(M.bk(B.MID22, ns[t], Wv, R2) + M.bk(M.EMPTY, ns[t], Wv, R1)))
    allL = []
    for typ in ("closed", "open"):
        s1, s2 = M.START[typ]
        V1 = M.stack([A.mat(e, ns[0], Wv, 1, 9) for e in s1]); V2 = M.stack([A.mat(e, ns[0], Wv, 1, 9) for e in s2])
        for t in range(1, L):
            allL.append(V2)
            V1, V2 = (M.stack(M.fw(M.MID11, ns[t], Wv, V1) + M.fw(M.EMPTY, ns[t], Wv, V2)),
                      M.stack(M.fw(B.MID22, ns[t], Wv, V2) + M.fw(B.MID12, ns[t], Wv, V1)))
    return np.vstack(allL), np.vstack(allR)

def worst_ratio(X, diag_off):
    """max |off|/diag over rows; returns inf if some diag < 0 or diag = 0 with off != 0."""
    w = 0.0
    for d, o in diag_off:
        a, b = X[:, d], X[:, o]
        if (a < 0).any() or ((a == 0) & (b != 0)).any(): return np.inf
        m = a > 0
        if m.any(): w = max(w, (np.abs(b[m]) / a[m]).max())
    return w

if __name__ == "__main__":
    fs = [float(x) for x in os.environ.get("FS", "0.5,1,10").split(",")]
    for s in sys.argv[1:]:
        ns = [int(x) for x in s.split(",")]; Ws = M.wclosed(ns); out = []
        for f in fs:
            Lx, Rx = sets(ns, Ws * f)
            out.append((f, round(worst_ratio(Lx, [(0, 1), (4, 3)]), 4), round(worst_ratio(Rx, [(4, 5), (8, 7)]), 4)))
        print(f"n = {ns}, W* = {Ws:.3f}: (W/W*, max off/diag left, right) = {out}  [<= 1 means (B_L), (B_R) hold]", flush=True)
