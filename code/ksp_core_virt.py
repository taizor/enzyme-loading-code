"""Test: in the symbolic core tails (kinds a, b, c) replace the alternating similarity (G, V), G = s P, V = (p, -q) or (-q, p)
with p + q = P - 1, by the END POINTS of that segment:  V in {(P-1, 0), (0, -(P-1)), (-(P-1), 0), (0, P-1)}  (tails are linear in V,
the conditions are concave in the tail, so the end points cover every p).  G = (-1)^k P.  Then the conditions at W = W*:
exact minimum over all single-variable prefixes (j >= 1), (C2), (C3), and (C1) or [(D) and (E_K) and (E_P)].
Usage: ksp_core_virt.py n0,..,nL | special | rand T N seed"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "build"]
import numpy as np, random, itertools, sympy as sp
import ksp_core_sym as CS
A, B = CS.A, CS.B
from ksp_hdead import hD
import os; DEPTH = int(os.environ.get('DEPTH', '0')); ALLT = bool(os.environ.get('ALLT')); ALLR = [0, 0, 0, 0]; CR = [0] * 6; CRJ = {}; MD = [0] * 8; SD = [0] * 6
TL_ = CS.tails(); F = sp.lambdify((CS.a, CS.c, CS.W, CS.G, CS.V1, CS.V2, CS.TH, CS.RB), sp.Matrix([t for _, _, t in TL_]), "numpy")
FIRST = [A.lam(Lt, [A.TL.INIT], A.L1) for Lt, (vb, ch) in A.LET["first"] if len(vb) == 1]
MID = [A.lam(Lt, A.L1, A.L1) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 1]
def run(ns):
    L = len(ns) - 1; Wv = A.wstar(ns); tot = np.zeros(6, int); out = []
    V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in FIRST]); pref = {0: V}
    for t in range(1, L - 2):
        V = np.vstack([V @ A.mat(e, ns[t], Wv) for e in MID]); V = np.unique(V[np.abs(V).max(1) > 0], axis=0); pref[t] = V
    for j in range(1, L - 2):
        k = L - 1 - j; P = float(np.prod([m + 1 for m in ns[j + 1:L]])); th = (ns[L] + 1) / (Wv - ns[L] + 1)
        for t in range(L - 1, j, -1): th = (th + ns[t]) / (Wv - ns[t] + 1)
        rb = float(np.prod([Wv - m + 1 for m in ns[j + 1:L]])); S = []
        if DEPTH == 3:     # k = 2: exact; k >= 3: three lowest suffix tiers resolved, remainder R = P/((n1+1)(n2+1)(n3+1)) - 1 split at its end points
            sg = (-1) ** k; n1 = ns[j + 1]; n2 = ns[j + 2]; VV = []
            if k == 2: plist = [n1 * (n2 + 1)]
            else:
                n3 = ns[j + 3]; R = P / ((n1 + 1) * (n2 + 1) * (n3 + 1)) - 1; base = P * n1 / (n1 + 1) + P * n3 / ((n1 + 1) * (n2 + 1) * (n3 + 1))
                plist = [base, base + R]
            for p_ in plist:
                q_ = P - 1 - p_; VV += [(sg * p_, -sg * q_), (-sg * q_, sg * p_)]
        elif DEPTH == 2:     # the two lowest suffix tiers resolved: first-fed component s p, the other -s q, p + q = P - 1,
            n1, n2 = ns[j + 1], ns[j + 2]; sg = (-1) ** k   # p >= P n1/(n1+1), q >= P n2/((n1+1)(n2+1))   (k >= 2)
            pl = P * n1 / (n1 + 1); ph = P - 1 - P * n2 / ((n1 + 1) * (n2 + 1)); VV = []
            for p_ in (pl, ph):
                q_ = P - 1 - p_; VV += [(sg * p_, -sg * q_), (-sg * q_, sg * p_)]
        elif DEPTH == 0: VV = [(P - 1, 0), (0, -(P - 1)), (-(P - 1), 0), (0, P - 1)]
        else:      # one tier resolved: V = -(b+1) V' + v_top, V' at the end points for the segment [j+1, L-2], v_top = (0,-b) or (-b,0)
            b_ = ns[L - 1]; P1 = P / (b_ + 1); VV = [(-(b_ + 1) * w1 + t1, -(b_ + 1) * w2 + t2) for (w1, w2) in ((P1 - 1, 0), (0, -(P1 - 1)), (-(P1 - 1), 0), (0, P1 - 1)) for (t1, t2) in ((0, -b_), (-b_, 0))]
        for v1, v2 in VV:
            S.append(np.array(F(ns[j], ns[L], Wv, (-1) ** k * P, v1, v2, th, rb), dtype=float))
        T_ = np.vstack(S); T_ = T_[np.abs(T_).max(1) > 0]; T_ = np.unique(T_ / np.abs(T_).max(1)[:, None], axis=0); sc = np.abs(T_).max(1)
        Vp = pref[j - 1]; neg = 0
        for i0 in range(0, len(T_), 4000):
            val = T_[i0:i0 + 4000] @ Vp.T; s2 = np.abs(T_[i0:i0 + 4000]) @ np.abs(Vp.T); s2[s2 == 0] = 1; neg += int(((val / s2).min(1) < -1e-11).sum())
        Pi = int(np.prod([v + 1 for v in ns[:j]])); GAM = 1 / (Wv - 2 * Pi + 2); TH = (1 + (2 * Pi - 2) / (Wv - 2 * Pi + 2)) * np.exp(6 * Pi / Wv ** 2) - 1
        hm, _ = A.h_pair(j - 1, ns, -T_[:, 1:3]); C1 = T_[:, 0] - hm
        C2 = np.minimum(T_[:, 4] - GAM * np.abs(T_[:, 3]) - TH * np.abs(T_[:, 5]), T_[:, 4]); C3 = np.minimum(T_[:, 8] - GAM * np.abs(T_[:, 6]) - TH * np.abs(T_[:, 7]), T_[:, 8])
        bad = C1 < -1e-11 * sc; fd = fe = 0
        if bad.any():
            Tb = T_[bad]; _, dm = hD(j - 1, ns, Tb[:, 1:3]); m_ = 2 * Pi - 2
            fd = int((Tb[:, 0] - dm < -1e-11 * sc[bad]).sum())
            EK = C1[bad] + Tb[:, 4] * (Wv - m_ - 1) - np.abs(Tb[:, 5]) * (m_ + 1) - np.abs(Tb[:, 3]); EP = C1[bad] + Tb[:, 8] * (Wv - m_ - 1) - np.abs(Tb[:, 7]) * (m_ + 1) - np.abs(Tb[:, 6])
            fe = int(((EK < -1e-11 * sc[bad]) | (EP < -1e-11 * sc[bad])).sum())
        if ALLT:      # (D), (E_K), (E_P) with the hypotheses of Lemma 122, for ALL tails
            m_ = 2 * Pi - 2; _, dmA = hD(j - 1, ns, T_[:, 1:3]); tol = 1e-11 * sc
            eK = T_[:, 4] * (Wv - m_ - 1) - np.abs(T_[:, 5]) * (m_ + 1); eP = T_[:, 8] * (Wv - m_ - 1) - np.abs(T_[:, 7]) * (m_ + 1)
            aD = int((T_[:, 0] - dmA < -tol).sum()); aH = int(((T_[:, 4] < -tol) | (T_[:, 8] < -tol) | (eK < -tol * Wv) | (eP < -tol * Wv)).sum())
            aE = int(((C1 + eK - np.abs(T_[:, 3]) < -tol) | (C1 + eP - np.abs(T_[:, 6]) < -tol)).sum())
            ALLR[0] += aD; ALLR[1] += aH; ALLR[2] += aE; ALLR[3] += len(T_)
            # crude version of (E_K), (E_P): h <= X' (|u1| + |u2|), only for tails with that row
            Xv = ns[0] + 1
            for t_ in range(1, j): Xv = (ns[t_] + 1) * Xv + (ns[t_] if t_ % 2 else 0)
            cr = T_[:, 0] - Xv * (np.abs(T_[:, 1]) + np.abs(T_[:, 2])); hasK = np.abs(T_[:, 3:6]).max(1) > 0; hasP = np.abs(T_[:, 6:9]).max(1) > 0
            CR[0] += int(hasK.sum()); CR[1] += int(((cr + eK - np.abs(T_[:, 3]) < -tol) & hasK).sum()); CR[2] += int(hasP.sum()); CR[3] += int(((cr + eP - np.abs(T_[:, 6]) < -tol) & hasP).sum())
            CR[4] += int((~hasK | ~hasP).sum()); CR[5] += int(((cr < -tol) & (~hasK | ~hasP)).sum())
            fcr = (cr < -tol) & (~hasK | ~hasP)
            if fcr.any(): CRJ[(j, ns[0], len(ns))] = CRJ.get((j, ns[0], len(ns)), 0) + int(fcr.sum())
            # crude with the true Z': h <= X' max + Z' min on both sides
            fz = (T_[:, 0] - (Xv * np.abs(T_[:, 1:3]).max(1) + (lambda Z: Z)(0) * 0) < -1e9)  # placeholder
            # medium bound h <= X' max|v| + Z' min|v| (Prop 102); Z' = Z_{j-1}
            Zv = ns[0]
            for t_ in range(1, j): Zv = (ns[t_] + 1) * Zv + (ns[t_] if t_ % 2 == 0 else 0)
            mx = np.abs(T_[:, 1:3]).max(1); mn = np.abs(T_[:, 1:3]).min(1); mixed = T_[:, 1] * T_[:, 2] <= 0
            hb = Xv * mx + Zv * mn; c1m = T_[:, 0] - hb
            okC1 = c1m >= -tol; lack = ~hasK | ~hasP
            MD[0] += int(lack.sum()); MD[1] += int((lack & ~okC1).sum())
            # tails where the medium (C1) fails: they need (D); test hD <= hb - min|v| (mixed) and record the rest
            need = ~okC1; MD[2] += int(need.sum()); MD[3] += int((need & lack).sum())
            hdb = np.where(mixed, hb - mn, hb - mn)       # same bound tried for same-sign tails too
            MD[4] += int((need & (T_[:, 0] - hdb < -tol)).sum()); MD[5] += int((need & ~mixed).sum())
            # validity of the bounds against the exact functions on all tails
            MD[6] += int((hm > hb * (1 + 1e-12) + tol).sum()); MD[7] += int((dmA > hdb * (1 + 1e-12) + tol).sum())
            # sided bounds (Lemma 82 margin; Cor 120/121 gaps).  direction d = -t_U.  big side (mixed): (positive comp. larger) XOR (j-1 odd)
            d = -T_[:, 1:3]; pc = d.max(1); ncm = -d.min(1)
            big = np.where(mixed, (pc >= ncm) ^ ((j - 1) % 2 == 1), True)
            plus = d.min(1) >= 0; bigS = plus ^ ((j - 1) % 2 == 1)       # same sign: big side is + at even t, - at odd t (t = j-1)
            hs = np.where(mixed & ~big, hb - (mx - mn), np.where(mixed, hb, np.where(bigS, Xv * mx, (Xv - 1) * mx)))
            hds = np.where(mixed, np.where(big, hs - (2 * mx if j >= 2 else mx), hs - mn), (Xv - 1) * mx)
            okS = T_[:, 0] - hs >= -tol
            SD[0] += int((lack & ~okS).sum()); SD[1] += int((~okS).sum()); SD[2] += int((~okS & (T_[:, 0] - hds < -tol)).sum())
            SD[3] += int((hm > hs * (1 + 1e-12) + tol).sum()); SD[4] += int((dmA > hds * (1 + 1e-12) + tol).sum()); SD[5] += int((~okS & ~mixed).sum())
            fD = ~okS & (T_[:, 0] - hds < -tol)
            if fD.any():
                gapx = hm - dmA
                for i in np.where(fD)[0][:3]:
                    print(f"   DIAG n={ns} j={j}: mixed {bool(mixed[i])} big {bool(big[i])} |d| max {mx[i]:.4g} min {mn[i]:.4g}; exact h {hm[i]:.6g} vs sided {hs[i]:.6g}; exact gap h-hD {gapx[i]:.6g} vs used {hs[i]-hds[i]:.6g}; need t_f - hD >= 0: t_f {T_[i,0]:.6g} hD {dmA[i]:.6g}; Pi {Pi} X' {Xv} Z' {Zv}")
            fC = lack & ~okS
            for i in np.where(fC)[0][:2]:
                print(f"   DIAGC n={ns} j={j}: mixed {bool(mixed[i])} d = {(-T_[i,1:3]).round(4)}; exact h {hm[i]:.6g} vs used {hs[i]:.6g}; t_f {T_[i,0]:.6g}; X' {Xv} Z' {Zv}")
        r = [neg, int((C2 < -1e-11 * sc).sum()), int((C3 < -1e-11 * sc).sum()), int(bad.sum()), fd, fe]; tot += np.array(r)
        out.append(f"j={j}: tails {len(T_)}, neg {r[0]}, C2 {r[1]}, C3 {r[2]}, C1 {r[3]} (D {r[4]}, E {r[5]})")
    print(f"n = {ns}: " + "; ".join(out), flush=True); return tot
if __name__ == "__main__":
    if _a[1] == "rand":
        random.seed(int(_a[4])); sizes = [[random.choice([1, 1, 2, 3, 4, 9]) for _ in range(int(_a[2]))] for _ in range(int(_a[3]))]
    elif _a[1] == "bigc":
        random.seed(int(_a[3])); sizes = [[random.choice([1, 1, 2, 3, 9]) for _ in range(int(_a[2]) - 1)] + [random.choice([20, 60, 100, 300])] for _ in range(int(_a[4]))]
    elif _a[1] == "special": sizes = [[1] * T for T in (5, 6, 7)] + [list(p) for p in itertools.product([1, 2], repeat=5)]
    else: sizes = [[int(v) for v in _a[1].split(",")]]
    S = np.zeros(6, int)
    for ns in sizes: S += run(ns)
    if ALLT: print("crude (C1) failures by (j, n_0, T):", CRJ)
    if ALLT: print(f"SIDED: (C1) fails on {SD[0]} tails lacking a row, on {SD[1]} in total ({SD[5]} same-sign); (D) with the sided hD bound fails on {SD[2]}; bound violations h {SD[3]}, hD {SD[4]}")
    if ALLT: print(f"medium h <= X' max + Z' min: (C1) on {MD[0]} tails lacking a row fails {MD[1]}; (C1) fails on {MD[2]} tails in total ({MD[3]} lacking a row, {MD[5]} same-sign); (D) with hD <= h_med - min|v| fails on {MD[4]} of them; bound violations: h > h_med {MD[6]}, hD > h_med - min {MD[7]}")
    if ALLT: print(f"crude h <= X'(|u1|+|u2|): (E_K) on {CR[0]} tails with a K row fails {CR[1]}; (E_P) on {CR[2]} tails with a P row fails {CR[3]}; crude (C1) on the {CR[4]} tails lacking a K or a P row fails {CR[5]}")
    if ALLT: print(f"ALL {ALLR[3]} tails: (D) fails {ALLR[0]}; hypotheses k1, p2 >= 0, E_K, E_P >= 0 fail {ALLR[1]}; (E_K) or (E_P) inequality fails {ALLR[2]}")
    print(f"TOTAL {len(sizes)} sizes: negative on a prefix {S[0]}; (C2) {S[1]}; (C3) {S[2]}; (C1) fails {S[3]}, of these (D) fails {S[4]}, (E_K) or (E_P) fails {S[5]}")
