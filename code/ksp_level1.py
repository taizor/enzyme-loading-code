"""Lemma 74 (single-variable middle letters at level 1), checked on every middle vertex letter with one variable.
Blocks on U = (f, e1, e2), K = (c, d1, d2), P = (p, q1, q2):
  U -> U = [[1, a, b], [0, g, 0], [0, 0, g]]   (an affine map y -> g y + (a, b) of y = (e1, e2)/f)
  X : U -> U only (kills K and P);  C0 : U -> U, K -> K, P -> P with K -> K = P -> P = [[-1, -a, -b], [0, W - g, 0], [0, 0, W - g]];
  C1: U -> U and U -> K = U -> U + W E_{f,e1} (kills K and P);  FC: U -> U and U -> P = U -> U + W E_{f,e2} (kills K and P).
No other level-1 entries."""
import pickle, sympy as sp
W, n = sp.symbols("W n")
LET = pickle.load(open("ksp_vletters.pkl", "rb"))
B = {"U": [(0,0,1,0,0,1), (0,0,1,1,0,0), (0,0,1,0,1,0)], "K": [(1,0,0,0,0,1), (1,0,0,1,0,0), (1,0,0,0,1,0)],
     "P": [(0,1,0,0,0,1), (0,1,0,1,0,0), (0,1,0,0,1,0)]}
def blk(Lt, a, b):
    M = sp.zeros(3, 3)
    for (si, so), e in Lt.items():
        if si in B[a] and so in B[b]: M[B[a].index(si), B[b].index(so)] = sp.expand(e)
    return M
Z = sp.zeros(3, 3); ok = True; cnt = 0
for Lt, (vb, ch) in LET["mid"]:
    if len(vb) != 1: continue
    cnt += 1; kind = vb[0][0]; UU = blk(Lt, "U", "U")
    a, b, g = UU[0, 1], UU[0, 2], UU[1, 1]
    good = UU[0, 0] == 1 and UU[2, 2] == g and UU[1, 0] == UU[2, 0] == UU[1, 2] == UU[2, 1] == 0
    exp = {}
    if kind == "C0":
        KK = sp.Matrix([[-1, -a, -b], [0, W - g, 0], [0, 0, W - g]]); exp = {("K", "K"): KK, ("P", "P"): KK}
    if kind == "C1": exp = {("U", "K"): UU + sp.Matrix([[0, W, 0], [0, 0, 0], [0, 0, 0]])}
    if kind == "FC": exp = {("U", "P"): UU + sp.Matrix([[0, 0, W], [0, 0, 0], [0, 0, 0]])}
    for x in "UKP":
        for y in "UKP":
            if (x, y) == ("U", "U"): continue
            want = exp.get((x, y), Z)
            if sp.expand(blk(Lt, x, y) - want) != Z: good = False
    lev1 = [k for k in Lt if sum(k[0][:3]) == 1 and sum(k[1][:3]) == 1]
    if any(si not in sum(B.values(), []) or so not in sum(B.values(), []) for si, so in lev1): good = False
    ok &= good
    if not good: print("FAIL", vb, ch)
print(f"{cnt} single-variable middle letters; Lemma 74 structure: {'ALL OK' if ok else 'FAILED'}")
