"""Symbolic core generators of kind d with the non-C0 letter on the TOP tier L-1 and the alternating word on tiers j+1..L-2 below it.
Generator: D_{S1}( D_letter(col) + exit ), exit (FC/C1 letters) = c8 * (z1 + b + W, z2 - a, g) or c8 * (-z1 - b, -z2 + a + W, -g),
z = +-theta_{L-1}, theta_{L-1} = (c+1)/(W-c+1) (kept as the symbol T1).  Symbols: a = n_j, c = n_L, W, m = n_{L-1}, (G, V1, V2) of S1, T1.
Usage: ksp_core_symt.py check n0,..,nL j"""
import sys, os
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import sympy as sp, numpy as np
import ksp_core_sym as CS
A, B = CS.A, CS.B
a, c, W = CS.a, CS.c, CS.W
m, G, V1, V2, T1 = sp.symbols("m G V1 V2 T1")
sys.argv = ["x", "1,1", "1"]
import ksp_risej_dec2 as D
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
        for name, gf, af, bf in D.SH.LETS:
            if name[:2] == "C0": continue
            gg, aa, bb = sp.sympify(gf(m)), sp.sympify(af(m)), sp.sympify(bf(m))
            u = dead(cv, gg, aa, bb)
            exits = [(None, [sp.Integer(0)] * 9)]
            if name[:2] in ("FC", "C1"):
                exits = []
                for s1 in (1, -1):
                    for s2 in (1, -1):
                        z1, z2 = s1 * T1, s2 * T1; e = [sp.Integer(0)] * 9; r0 = cv[8]
                        if name[:2] == "FC": e[0:3] = [r0 * (z1 + bb + W), r0 * (z2 - aa), r0 * gg]
                        else: e[3:6] = [r0 * (-z1 - bb), r0 * (-z2 + aa + W), -r0 * gg]
                        exits.append(((s1, s2), e))
            for sg, e in exits:
                v = dead([x + y for x, y in zip(u, e)], G, V1, V2)
                out.append((("t", ci, name) + ((sg,) if sg else ()), [sp.expand(x) for x in v]))
    return out
if __name__ == "__main__" and _a[1] == "check":
    import ksp_core_dec as CD
    ns = [int(v) for v in _a[2].split(",")]; j = int(_a[3]); L = len(ns) - 1; Wv = A.wstar(ns); th = (ns[L] + 1) / (Wv - ns[L] + 1)
    Gs = gens(); f = sp.lambdify((a, c, W, m, G, V1, V2, T1), sp.Matrix([g for _, g in Gs]), "numpy"); S = []
    for first in (0, 1):
        g_, v1_, v2_ = CD.alt(ns[j + 1:L - 1], first); S.append(np.array(f(ns[j], ns[L], Wv, ns[L - 1], g_, v1_, v2_, th), dtype=float).reshape(len(Gs), 9))
    S = np.vstack(S); S = S[np.abs(S).max(1) > 0]; S = np.unique(np.round(S / np.abs(S).max(1)[:, None], 9), axis=0)
    cols_ = np.zeros((len(B.GEN2F), 9))
    for k, ents in enumerate(B.GEN2F):
        for jj, ff in ents: cols_[k, jj] = ff(ns[L], Wv)
    D.RAW = True; Gm = D.chat(ns, Wv, j, cols_); lab = list(D.LAB)
    keep = [i for i, lb in enumerate(lab) if lb != 'a' and lb[0] == 'd' and lb[1] == L - 1 and CD.isalt(ns[j + 1:L - 1], lb[4])]
    N = Gm[keep]; N = N[np.abs(N).max(1) > 0]; N = np.unique(np.round(N / np.abs(N).max(1)[:, None], 9), axis=0)
    sS = {tuple(r) for r in S}; sN = {tuple(r) for r in N}
    print(f"n = {ns}, j = {j}: symbolic top-tier kind-d generators {len(sS)} distinct, numerical {len(sN)}; only symbolic {len(sS - sN)}, only numerical {len(sN - sS)}")
