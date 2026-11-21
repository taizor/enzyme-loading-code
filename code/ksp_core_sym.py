"""Symbolic small-core generators (kinds a, b, c of Lemma 112 with the alternating word on the whole suffix) and their
level-1 tails t = R_j g, in the symbols
   a = n_j, c = n_L, W, (G, V1, V2) = the composed similarity of the alternating word on tiers j+1..L-1,
   TH = theta_j (KP box), RB = rhobar_j = prod_{j<i<L}(W - n_i + 1).
 gens():  list of (label, 9-vector);  tails(): list of (label, rise letter index, 9-vector), cached in ksp_core_sym.pkl.
 check n0,..,nL j : numerical comparison with the core tails built by ksp_risej_dec2.chat (both alternating phases) at W = W*.
Kind d (a letter that is not C0 on tier j+1) is not included yet.
Usage: ksp_core_sym.py build | check n0,..,nL j"""
import sys, pickle, os
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import sympy as sp, numpy as np
import ksp_l1class as A, ksp_l12class as B
n, W = A.n, A.W
a, c, G, V1, V2, TH, RB = sp.symbols("a c G V1 V2 TH RB")
L1, L2, ST2 = A.L1, B.L2, B.ST2
def cols():
    out = []
    for cd in B.GEN2:
        v = [sp.Integer(0)] * 9
        for jx, e in cd.items(): v[L2.index(ST2[jx])] = sp.sympify(e).subs(n, c)
        out.append(v)
    return out
def Dm(vec): return [vec[0] + vec[2] * V2, vec[1] - vec[2] * V1, G * vec[2]]
def gens():
    out = []
    for s1 in (1, -1):
        for s2 in (1, -1): out.append((("a", s1, s2), [0, 0, 0, 0, 0, 0, s1 * TH, s2 * TH, 1]))
    for ci, cv in enumerate(cols()):
        if all(e == 0 for e in cv[:6]): continue
        d = [sp.Integer(0)] * 9
        for off in (0, 3):
            if any(e != 0 for e in cv[off:off + 3]): d[off:off + 3] = Dm(cv[off:off + 3])
        if all(e == 0 for e in cv[6:]): out.append((("b", ci), d)); continue
        for s1 in (1, -1):
            for s2 in (1, -1):
                g = list(d); g[6:9] = [RB * cv[8] * s1 * TH, RB * cv[8] * s2 * TH, RB * cv[8]]; out.append((("c", ci, s1, s2), g))
    return out
def rise():
    return [sp.Matrix(9, 9, lambda i, k: sp.sympify(Lt.get((L1[i], L2[k]), 0)).subs(n, a))
            for kk, (Lt, (vb, ch)) in enumerate(A.LET["mid"]) if len(vb) == 2 and kk in B.GM]
def tails():
    if os.path.exists("ksp_core_sym.pkl"): return pickle.load(open("ksp_core_sym.pkl", "rb"))
    R = rise(); out = []
    for lab, g in gens():
        gv = sp.Matrix(g)
        for ri, M in enumerate(R):
            t = (M * gv).applyfunc(sp.expand)
            if any(e != 0 for e in t): out.append((lab, ri, list(t)))
    pickle.dump(out, open("ksp_core_sym.pkl", "wb")); return out
if __name__ == "__main__":
    T_ = tails(); print(len(gens()), "symbolic core generators (kinds a, b, c);", len(T_), "nonzero symbolic tails")
    if _a[1] == "check":
        sys.argv = ["x", "1,1", "1"]
        import ksp_risej_dec2 as D, ksp_core_dec as CD
        ns = [int(v) for v in _a[2].split(",")]; j = int(_a[3]); L = len(ns) - 1; Wv = A.wstar(ns)
        th = (ns[L] + 1) / (Wv - ns[L] + 1)
        for t in range(L - 1, j, -1): th = (th + ns[t]) / (Wv - ns[t] + 1)
        rb = float(np.prod([Wv - m + 1 for m in ns[j + 1:L]]))
        f = sp.lambdify((a, c, W, G, V1, V2, TH, RB), sp.Matrix([t for _, _, t in T_]), "numpy"); S = []
        for first in (0, 1):
            g_, v1_, v2_ = CD.alt(ns[j + 1:L], first); S.append(np.array(f(ns[j], ns[L], Wv, g_, v1_, v2_, th, rb), dtype=float))
        S = np.vstack(S); S = S[np.abs(S).max(1) > 0]; S = np.unique(np.round(S / np.abs(S).max(1)[:, None], 9), axis=0)
        cols_ = np.zeros((len(B.GEN2F), 9))
        for k, ents in enumerate(B.GEN2F):
            for jj, ff in ents: cols_[k, jj] = ff(ns[L], Wv)
        D.RAW = True; Gm = D.chat(ns, Wv, j, cols_); lab = list(D.LAB)
        keep = [i for i, lb in enumerate(lab) if lb == 'a' or (lb[0] in ('b', 'c') and CD.isalt(ns[j + 1:L], lb[1:4]))]
        Gc = Gm[keep]; N = np.vstack([(A.mat(e, ns[j], Wv) @ Gc.T).T for e in B.MID12]); N = N[np.abs(N).max(1) > 0]
        N = np.unique(np.round(N / np.abs(N).max(1)[:, None], 9), axis=0)
        sS = {tuple(r) for r in S}; sN = {tuple(r) for r in N}
        print(f"n = {ns}, j = {j}: symbolic tails evaluated {len(sS)} distinct, numerical core tails (a, b, c) {len(sN)} distinct; "
              f"only symbolic {len(sS - sN)}, only numerical {len(sN - sS)}")
