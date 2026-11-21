"""Symbolic small-core generators of kind d (Lemma 112) with the non-C0 letter on tier j+1 and the alternating word on
tiers j+2..L-1, and their level-1 tails t = R_j g.  Symbols:
   a = n_j, c = n_L, W, m = n_{j+1}, (G, V1, V2) = similarity of the alternating word on tiers j+2..L-1,
   T1 = theta_{j+1}, R1 = rho_{j+1} = prod_{j+1<i<L}(W - n_i + 1).
 gens(): list of (label, 9-vector);  tails(): (label, rise index, 9-vector), cached in ksp_core_symd.pkl.
 check n0,..,nL j : comparison with the numerical kind-d core tails (ksp_risej_dec2.chat) at W = W*.
Usage: ksp_core_symd.py build | check n0,..,nL j"""
import sys, pickle, os
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import sympy as sp, numpy as np
import ksp_core_sym as CS
A, B = CS.A, CS.B
a, c, W = CS.a, CS.c, CS.W
m, G, V1, V2, T1, R1 = sp.symbols("m G V1 V2 T1 R1")
sys.argv = ["x", "1,1", "1"]
import ksp_risej_dec2 as D
LETS4 = ("X:10/01", "X:10/00", "C1:10/00", "FC:10/01") if os.environ.get("D4") else None   # D4=1: the four letters g = -n
def Dmap(g, v1, v2, x): return [x[0] + x[2] * v2, x[1] - x[2] * v1, g * x[2]]
def dead(col, g, v1, v2):
    out = [sp.Integer(0)] * 9
    for off in (0, 3):
        if any(e != 0 for e in col[off:off + 3]): out[off:off + 3] = Dmap(g, v1, v2, col[off:off + 3])
    return out
def gens():
    out = []
    for ci, cv in enumerate(CS.cols()):
        if all(e == 0 for e in cv[:6]) or all(e == 0 for e in cv[6:]): continue
        u0 = dead(cv, G, V1, V2)
        for name, gf, af, bf in D.SH.LETS:
            if name[:2] == "C0" or (LETS4 and name not in LETS4): continue
            gg, aa, bb = sp.sympify(gf(m)), sp.sympify(af(m)), sp.sympify(bf(m))
            u = dead(u0, gg, aa, bb)
            if name[:2] in ("FC", "C1"):
                for s1 in (1, -1):
                    for s2 in (1, -1):
                        z1, z2 = s1 * T1, s2 * T1; e = [sp.Integer(0)] * 9; r0 = R1 * cv[8]
                        if name[:2] == "FC": e[0:3] = [r0 * (z1 + bb + W), r0 * (z2 - aa), r0 * gg]
                        else: e[3:6] = [r0 * (-z1 - bb), r0 * (-z2 + aa + W), -r0 * gg]
                        out.append((("d", ci, name, s1, s2), [sp.expand(x + y) for x, y in zip(u, e)]))
            else: out.append((("d", ci, name), [sp.expand(x) for x in u]))
    return out
def tails():
    if os.path.exists("ksp_core_symd.pkl"): return pickle.load(open("ksp_core_symd.pkl", "rb"))
    R = CS.rise(); out = []
    for lab, g in gens():
        gv = sp.Matrix(g)
        for ri, M in enumerate(R):
            t = (M * gv).applyfunc(sp.expand)
            if any(e != 0 for e in t): out.append((lab, ri, list(t)))
    pickle.dump(out, open("ksp_core_symd.pkl", "wb")); return out
if __name__ == "__main__":
    if _a[1] == "build": T_ = tails(); print(len(gens()), "symbolic kind-d generators;", len(T_), "nonzero symbolic tails", flush=True)
    if _a[1] == "check":
        import ksp_core_dec as CD
        ns = [int(v) for v in _a[2].split(",")]; j = int(_a[3]); L = len(ns) - 1; Wv = A.wstar(ns)
        th = (ns[L] + 1) / (Wv - ns[L] + 1)
        for t in range(L - 1, j + 1, -1): th = (th + ns[t]) / (Wv - ns[t] + 1)
        r1 = float(np.prod([Wv - q + 1 for q in ns[j + 2:L]]))
        Gs = gens(); f = sp.lambdify((a, c, W, m, G, V1, V2, T1, R1), sp.Matrix([g for _, g in Gs]), "numpy"); S = []
        for first in (0, 1):
            g_, v1_, v2_ = CD.alt(ns[j + 2:L], first); S.append(np.array(f(ns[j], ns[L], Wv, ns[j + 1], g_, v1_, v2_, th, r1), dtype=float).reshape(len(Gs), 9))
        S = np.vstack(S); S = S[np.abs(S).max(1) > 0]; S = np.unique(np.round(S / np.abs(S).max(1)[:, None], 9), axis=0)
        cols_ = np.zeros((len(B.GEN2F), 9))
        for k, ents in enumerate(B.GEN2F):
            for jj, ff in ents: cols_[k, jj] = ff(ns[L], Wv)
        D.RAW = True; Gm = D.chat(ns, Wv, j, cols_); lab = list(D.LAB)
        keep = [i for i, lb in enumerate(lab) if lb[0] == 'd' and lb[1] == j + 1 and CD.isalt(ns[j + 2:L], lb[3])]
        N = Gm[keep]; N = N[np.abs(N).max(1) > 0]; N = np.unique(np.round(N / np.abs(N).max(1)[:, None], 9), axis=0)
        sS = {tuple(r) for r in S}; sN = {tuple(r) for r in N}
        print(f"n = {ns}, j = {j}: symbolic kind-d generators {len(sS)} distinct, numerical {len(sN)} distinct; only symbolic {len(sS - sN)}, only numerical {len(sN - sS)}")
