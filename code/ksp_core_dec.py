"""Decoupled criterion (C1)-(C3) for the tails of the SMALL CORE only (kinds a, b, c with the alternating word on the whole
suffix; kind d with the non-C0 letter on tier j+1 and the alternating word above), classes rising at 1 <= j <= L-3, and the
pairing with the two-variable first letters for j = 0.  Numerical.  Usage: ksp_core_dec.py rand T nsizes seed | sizes n0,..,nL | special"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "1,1", "1"]
import numpy as np, random, itertools
import ksp_risej_dec2 as D
A, B = D.A, D.B
import os; HD = bool(os.environ.get('HD')); EKIND = bool(os.environ.get('EKIND')); TOPD = bool(os.environ.get('TOPD')); D4ONLY = ("X:10/01", "X:10/00", "C1:10/00", "FC:10/01") if os.environ.get('D4ONLY') else None; TOT2 = [0, 0, 0, 0, 0, 0]; RAT = [0.0, np.inf, np.inf, 0.0, 0.0]; HYP = [0, 0, 0.0]
import collections; SIG = collections.Counter()
def alt(seg, first):
    G, V = 1.0, np.zeros(2)
    for t, n in enumerate(seg):
        v = np.array([0.0, -n]) if (t + first) % 2 == 0 else np.array([-n, 0.0]); G, V = -(n + 1) * G, -(n + 1) * V + v
    return (round(G, 6) + 0.0, round(V[0], 6) + 0.0, round(V[1], 6) + 0.0)
def isalt(seg, gv): return len(seg) == 0 or tuple(round(float(x), 6) + 0.0 for x in gv) in (alt(seg, 0), alt(seg, 1))
def run(ns, fac=1.0):
    L = len(ns) - 1; Ws = A.wstar(ns); Wv = fac * Ws
    cols = np.zeros((len(B.GEN2F), 9))
    for c, ents in enumerate(B.GEN2F):
        for jj, f in ents: cols[c, jj] = f(ns[L], Wv)
    V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in D.FIRST]); pref = {0: V}
    for t in range(1, L - 2):
        V = np.vstack([V @ A.mat(e, ns[t], Wv) for e in D.MID]); V = np.unique(V[np.abs(V).max(1) > 0], axis=0); pref[t] = V
    out = []; tot = [0, 0, 0, 0]
    for j in range(0, L - 2):
        D.RAW = True; Gm = D.chat(ns, Wv, j, cols); lab = list(D.LAB); keep = []
        for i, lb in enumerate(lab):
            if TOPD:
                if lb != 'a' and lb[0] == 'd' and lb[1] == L - 1 and isalt(ns[j + 1:L - 1], lb[4]): keep.append(i)
                continue
            if D4ONLY:
                if lb != 'a' and lb[0] == 'd' and lb[1] == j + 1 and lb[2] in D4ONLY and isalt(ns[j + 2:L], lb[3]): keep.append(i)
                continue
            if lb == 'a': keep.append(i)
            elif lb[0] in ('b', 'c') and isalt(ns[j + 1:L], lb[1:4]): keep.append(i)
            elif lb[0] == 'd' and lb[1] == j + 1 and isalt(ns[j + 2:L], lb[3]) and not EKIND: keep.append(i)
            elif lb[0] == 'e' and lb[1] == j + 1 and EKIND: keep.append(i)
        Gc = Gm[keep]; Gc = Gc[np.abs(Gc).max(1) > 0]; Gc = np.unique(Gc / np.abs(Gc).max(1)[:, None], axis=0)
        if j == 0:
            V0 = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in B.FIRST2]); m0 = V0 @ Gc.T; sc = np.abs(V0) @ np.abs(Gc.T); sc[sc == 0] = 1
            out.append(f"j=0: core {len(Gc)}, min {(m0 / sc).min():.1e}"); tot[0] += int(((m0 / sc) < -1e-11).sum()); continue
        T_ = np.vstack([(A.mat(e, ns[j], Wv) @ Gc.T).T for e in B.MID12]); T_ = T_[np.abs(T_).max(1) > 0]
        T_ = np.unique(T_ / np.abs(T_).max(1)[:, None], axis=0); sc = np.abs(T_).max(1)
        Vp = pref[j - 1]; val = T_ @ Vp.T; s2 = np.abs(T_) @ np.abs(Vp.T); s2[s2 == 0] = 1; neg = int(((val / s2).min(1) < -1e-11).sum())
        Pi = int(np.prod([v + 1 for v in ns[:j]])); GAM = 1 / (Wv - 2 * Pi + 2); TH = (1 + (2 * Pi - 2) / (Wv - 2 * Pi + 2)) * np.exp(6 * Pi / Wv ** 2) - 1
        hm, _ = A.h_pair(j - 1, ns, -T_[:, 1:3]); C1 = T_[:, 0] - hm
        C2 = np.minimum(T_[:, 4] - GAM * np.abs(T_[:, 3]) - TH * np.abs(T_[:, 5]), T_[:, 4])
        C3 = np.minimum(T_[:, 8] - GAM * np.abs(T_[:, 6]) - TH * np.abs(T_[:, 7]), T_[:, 8])
        f1, f2, f3 = int((C1 < -1e-11 * sc).sum()), int((C2 < -1e-11 * sc).sum()), int((C3 < -1e-11 * sc).sum())
        if HD and f1:
            from ksp_hdead import hD
            badm = C1 < -1e-11 * sc; Tb = T_[badm]; scb = sc[badm]; _, dm = hD(j - 1, ns, Tb[:, 1:3]); fd = int((Tb[:, 0] - dm < -1e-11 * scb).sum())
            m_ = 2 * Pi - 2; base = C1[badm]
            gap = hm[badm] - dm; mixed = Tb[:, 1] * Tb[:, 2] < 0; mn = np.minimum(np.abs(Tb[:, 1]), np.abs(Tb[:, 2])); mx = np.maximum(np.abs(Tb[:, 1]), np.abs(Tb[:, 2]))
            RAT[0] = max(RAT[0], float((-base / gap).max())); 
            if mixed.any(): RAT[1] = min(RAT[1], float((gap[mixed] / mx[mixed]).min())); RAT[2] = min(RAT[2], float((gap[mixed] / np.maximum(mn[mixed], 1e-300)).min())); RAT[3] = max(RAT[3], float((-base[mixed] / mx[mixed]).max())); RAT[4] = max(RAT[4], float((-base[mixed] / np.maximum(mn[mixed], 1e-300)).max()))
            EK = base + Tb[:, 4] * (Wv - m_ - 1) - np.abs(Tb[:, 5]) * (m_ + 1) - np.abs(Tb[:, 3])
            EP = base + Tb[:, 8] * (Wv - m_ - 1) - np.abs(Tb[:, 7]) * (m_ + 1) - np.abs(Tb[:, 6])
            eK = Tb[:, 4] * (Wv - m_ - 1) - np.abs(Tb[:, 5]) * (m_ + 1); eP = Tb[:, 8] * (Wv - m_ - 1) - np.abs(Tb[:, 7]) * (m_ + 1)
            HYP[0] += int((Tb[:, 4] < 0).sum() + (Tb[:, 8] < 0).sum()); HYP[1] += int((eK < 0).sum() + (eP < 0).sum()); HYP[2] = max(HYP[2], (8 * Pi) / (Wv + 1))
            fk, fp = int((EK < -1e-11 * scb).sum()), int((EP < -1e-11 * scb).sum()); TOT2[0] += f1; TOT2[1] += fd; TOT2[2] += fk; TOT2[3] += fp
            out.append(f"[j={j}: of {f1} (C1) failures: (D) fails {fd}, (E_K) fails {fk}, (E_P) fails {fp}]")
            # sign pattern of t_U, and the alive bound against the exact minimum over the alive words (by the entering letter)
            import collections
            for a_, b_ in zip(np.sign(Tb[:, 1]), np.sign(Tb[:, 2])): SIG[(int(a_), int(b_))] += 1
            R = {j - 1: Tb}
            for t in range(j - 1, 0, -1): R[t - 1] = np.vstack([(A.mat(e, ns[t], Wv) @ R[t].T).T for e in A.MID["C0"]])
            nb = len(Tb); exK = np.full(nb, np.inf); exP = np.full(nb, np.inf)
            for s_ in range(1, j):
                for kind, ex in (("C1", exK), ("FC", exP)):
                    for e in A.MID[kind]:
                        Am = R[s_] @ A.mat(e, ns[s_], Wv)[:3].T; hm2, _ = A.h_pair(s_ - 1, ns, -Am[:, 1:3]); v = (Am[:, 0] - hm2).reshape(-1, nb).min(0)
                        np.minimum(ex, v, out=ex)
            for kind, ex in (("C0", exK), ("FC", exP)):
                for e in A.FIRST[kind]:
                    v = (R[0] @ A.mat(e, ns[0], Wv, 1, 9)[0]).reshape(-1, nb).min(0); np.minimum(ex, v, out=ex)
            TOT2[4] += int((exK < EK - 1e-9 * scb).sum()) + int((exP < EP - 1e-9 * scb).sum()); TOT2[5] += int((exK < -1e-11 * scb).sum()) + int((exP < -1e-11 * scb).sum())
        out.append(f"j={j}: core {len(Gc)}, tails {len(T_)}, neg {neg}, C1 {f1}, C2 {f2}, C3 {f3}"); tot[0] += neg; tot[1] += f1; tot[2] += f2; tot[3] += f3
    print(f"n = {ns}, W = {fac} W*: " + "; ".join(out), flush=True); return tot
if __name__ == "__main__":
    if _a[1] == "rand":
        random.seed(int(_a[4])); sizes = [[random.choice([1, 1, 2, 3, 4, 9]) for _ in range(int(_a[2]))] for _ in range(int(_a[3]))]
    elif _a[1] == "special": sizes = [[1] * T for T in (5, 6, 7)] + [list(p) for p in itertools.product([1, 2], repeat=5)]
    else: sizes = [[int(v) for v in _a[2].split(",")]]
    S = np.zeros(4, int)
    for ns in sizes: S += np.array(run(ns))
    if HD: print(f"(C1) failures {TOT2[0]}: dead condition (D) fails {TOT2[1]}, (E_K) fails {TOT2[2]}, (E_P) fails {TOT2[3]}; exact alive minimum below the bound (E): {TOT2[4]}; exact alive minimum negative: {TOT2[5]}; signs of t_U: {dict(SIG)}")
    if HD: print(f"hypotheses of the alive bound on the (C1)-failing tails: lead k1 or p2 < 0: {HYP[0]}; E_K or E_P < 0: {HYP[1]}; max 8 Pi_j/(W+1) = {HYP[2]:.3f}")
    if HD: print(f"max deficit/(h - hD) = {RAT[0]:.4f}; mixed tails: min (h - hD)/max|u| = {RAT[1]:.4f}, min (h - hD)/min|u| = {RAT[2]:.4f}, max deficit/max|u| = {RAT[3]:.4f}, max deficit/min|u| = {RAT[4]:.4f}")
    print(f"TOTAL over {len(sizes)} sizes: negative on a prefix (or j = 0) {S[0]}; (C1) fails {S[1]}; (C2) {S[2]}; (C3) {S[3]}")
