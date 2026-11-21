"""Mirror symmetry of the single-variable letters at level 1.  S exchanges the two U coordinates, K with P
(c <-> p, K1 <-> P2, K2 <-> P1).  Checks, at several integer (n, W), that
  the set of middle letters of kind C0 (X) is invariant under M -> S M S, and that C1 and FC are exchanged;
  the set of first letters of kind X is invariant, and C0 and FC are exchanged.
Usage: ksp_mirror.py"""
import sys, collections; sys.argv = ["x", "4", "1"]
import numpy as np, ksp_l1class as A
S = np.zeros((9, 9)); 
for i, j in enumerate([0, 2, 1, 6, 8, 7, 3, 5, 4]): S[i, j] = 1
key = lambda M: tuple(np.round(M, 6).ravel())
print("kinds of single-variable first letters:", collections.Counter(vb[0][0] for Lt, (vb, ch) in A.LET["first"] if len(vb) == 1), "; middle:", collections.Counter(vb[0][0] for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 1))
ok = True
for n, W in ((1, 50.0), (2, 77.0), (7, 1000.0), (30, 12345.0)):
    mid = {k: {key(A.mat(e, n, W)) for e in A.MID[k]} for k in A.MID}; mir = {k: {key(S @ A.mat(e, n, W) @ S) for e in A.MID[k]} for k in A.MID}
    fst = {k: {key(A.mat(e, n, W, 1, 9)) for e in A.FIRST[k]} for k in A.FIRST}; fmir = {k: {key(A.mat(e, n, W, 1, 9) @ S) for e in A.FIRST[k]} for k in A.FIRST}
    res = [mir["C0"] == mid["C0"], mir["X"] == mid["X"], mir["C1"] == mid["FC"], mir["FC"] == mid["C1"], fmir["X"] == fst["X"], fmir["C0"] == fst["FC"], fmir["FC"] == fst["C0"]]
    ok &= all(res); print(f"n = {n}, W = {W}: {res}")
print("mirror symmetry of the single-variable letters:", ok)
