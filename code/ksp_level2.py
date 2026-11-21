"""Lemma 75 (single-variable letters at level 2), checked on every single-variable middle vertex letter.
Level-2 rows KU, PU, KP (law pairs), columns (kt, pt, kp) (row pairs).  With (a, b, g) read off the level-1 U -> U block
[[1, a, b], [0, g, 0], [0, 0, g]] of the same letter (Lemma 74):
  KU -> KU = PU -> PU = [[1, 0, b], [0, 1, -a], [0, 0, g]]                     (all kinds)
  C0 : KP -> KP = [[-1, 0, -b], [0, -1, a], [0, 0, W - g]]                       (carrier)
  C1 : PU -> KP = -(PU -> PU) + W E_{pt,kp}                                       (enters K)
  FC : KU -> KP = (KU -> KU) + W E_{kt,kp}                                        (enters P)
and no other level-2 entries (X, C1, FC kill KP; nothing leaves KP except C0's carrier block)."""
import pickle, sympy as sp
W, n = sp.symbols("W n")
LET = pickle.load(open("ksp_vletters.pkl", "rb"))
U1 = [(0,0,1,0,0,1), (0,0,1,1,0,0), (0,0,1,0,1,0)]
RP = [(1,0,1), (0,1,1), (1,1,0)]
B2 = {"KU": [(1,0,1) + r for r in RP], "PU": [(0,1,1) + r for r in RP], "KP": [(1,1,0) + r for r in RP]}
def blk(Lt, A, B):
    M = sp.zeros(3, 3)
    for (si, so), e in Lt.items():
        if si in A and so in B: M[A.index(si), B.index(so)] = sp.expand(e)
    return M
Z = sp.zeros(3, 3); ok = True; cnt = 0
for Lt, (vb, ch) in LET["mid"]:
    if len(vb) != 1: continue
    cnt += 1; kind = vb[0][0]; UU = blk(Lt, U1, U1); a, b, g = UU[0, 1], UU[0, 2], UU[1, 1]
    S = sp.Matrix([[1, 0, b], [0, 1, -a], [0, 0, g]])
    exp = {("KU", "KU"): S, ("PU", "PU"): S}
    if kind == "C0": exp[("KP", "KP")] = sp.Matrix([[-1, 0, -b], [0, -1, a], [0, 0, W - g]])
    if kind == "C1": exp[("PU", "KP")] = -S + sp.Matrix([[0, 0, 0], [0, 0, W], [0, 0, 0]])
    if kind == "FC": exp[("KU", "KP")] = S + sp.Matrix([[0, 0, W], [0, 0, 0], [0, 0, 0]])
    good = True
    for x in B2:
        for y in B2:
            if sp.expand(blk(Lt, B2[x], B2[y]) - exp.get((x, y), Z)) != Z: good = False
    lev2 = [(si, so) for si, so in Lt if sum(si[:3]) == 2 and sum(so[:3]) == 2]
    allst = sum(B2.values(), [])
    if any(si not in allst or so not in allst for si, so in lev2): good = False
    ok &= good
    if not good: print("FAIL", vb, ch)
print(f"{cnt} single-variable middle letters; Lemma 75 structure: {'ALL OK' if ok else 'FAILED'}")
