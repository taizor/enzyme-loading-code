"""Decoupled criterion for the classes that rise at j <= L-3, with the extreme rays of the level-2 right cone C_j:
tails t = R_j rho (rise letter x extreme ray), then (C1) t_f >= h_{j-1}(-t_U) (exact support, Lemma 77) and (C2), (C3)
against the box of Lemma 93 with Pi_j = prod_{i<j}(n_i+1).  Also the exact minimum over all single-variable prefixes.
j = 0: two-variable first letters against the rays.  Numerical (float; rays by LP).
Usage: ksp_risej_dec.py n0,..,nL [fac]   or   ksp_risej_dec.py rand T nsizes seed [fac]"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "survey", "0", "5", "1"]
import numpy as np, random, collections
import ksp_rcone2 as RC
B, A = RC.B, RC.A
FIRST = [A.lam(Lt, [A.TL.INIT], A.L1) for Lt, (vb, ch) in A.LET["first"] if len(vb) == 1]
MID = [A.lam(Lt, A.L1, A.L1) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 1]
def run(ns, fac):
    L = len(ns) - 1; Ws = A.wstar(ns); Wv = fac * Ws
    cols = np.zeros((len(B.GEN2F), 9))
    for c, ents in enumerate(B.GEN2F):
        for jj, f in ents: cols[c, jj] = f(ns[L], Wv)
    R, tg = RC.extreme(cols, [(RC.NL[c],) for c in range(len(cols))]); rays = {L - 1: R}
    for t in range(L - 1, 0, -1):
        Rs = [(A.mat(e, ns[t], Wv) @ R.T).T for e in B.MID22]; R, tg = RC.extreme(np.vstack(Rs), [()] * (len(Rs) * len(R)))
        rays[t - 1] = R
    V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in FIRST]); pref = {0: V}
    for t in range(1, L - 2):
        V = np.vstack([V @ A.mat(e, ns[t], Wv) for e in MID]); V = np.unique(V[np.abs(V).max(1) > 0], axis=0); pref[t] = V
    out = []
    V0 = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in B.FIRST2]); m0 = (V0 @ rays[0].T); sc = np.abs(V0) @ np.abs(rays[0].T); sc[sc == 0] = 1
    out.append(f"j=0: {rays[0].shape[0]} rays, min {(m0 / sc).min():.1e}")
    for j in range(1, L - 2):
        T_ = np.vstack([(A.mat(e, ns[j], Wv) @ rays[j].T).T for e in B.MID12]); T_ = T_[np.abs(T_).max(1) > 0]
        T_ = np.unique(T_ / np.abs(T_).max(1)[:, None], axis=0); sc = np.abs(T_).max(1)
        Vp = pref[j - 1]; val = T_ @ Vp.T; s2 = np.abs(T_) @ np.abs(Vp.T); s2[s2 == 0] = 1; neg = int(((val / s2).min(1) < -1e-11).sum())
        Pi = int(np.prod([v + 1 for v in ns[:j]])); GAM = 1 / (Wv - 2 * Pi + 2); TH = (1 + (2 * Pi - 2) / (Wv - 2 * Pi + 2)) * np.exp(6 * Pi / Wv ** 2) - 1
        hm, _ = A.h_pair(j - 1, ns, -T_[:, 1:3]); C1 = T_[:, 0] - hm
        C2 = np.minimum(T_[:, 4] - GAM * np.abs(T_[:, 3]) - TH * np.abs(T_[:, 5]), T_[:, 4])
        C3 = np.minimum(T_[:, 8] - GAM * np.abs(T_[:, 6]) - TH * np.abs(T_[:, 7]), T_[:, 8])
        ok1, ok2, ok3 = C1 >= -1e-11 * sc, C2 >= -1e-11 * sc, C3 >= -1e-11 * sc
        out.append(f"j={j}: {rays[j].shape[0]} rays, {len(T_)} tails, negative on a prefix {neg}; (C1) fails {int((~ok1).sum())}, (C2) {int((~ok2).sum())}, (C3) {int((~ok3).sum())}")
    print(f"n = {ns}, W = {fac} W* = {Wv:.1f}: " + "; ".join(out), flush=True)
if __name__ == "__main__":
    if _a[1] == "rand":
        random.seed(int(_a[4])); fac = float(_a[5]) if len(_a) > 5 else 1.0
        for _ in range(int(_a[3])): run([random.choice([1, 1, 2, 3, 4]) for _ in range(int(_a[2]))], fac)
    else: run([int(v) for v in _a[1].split(",")], float(_a[2]) if len(_a) > 2 else 1.0)
