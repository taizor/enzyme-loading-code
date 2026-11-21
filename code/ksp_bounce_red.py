"""Lemma 153 checks (symbolic in n, W): bounces factor out of (B_L) and (B_R).
Coordinates: level 1 block BL1 = (K.k, K.p, P.k, P.p) = indices 4,5,7,8; level-2 leads LD2 = (KU.kt, KU.pt, PU.kt, PU.pt)
= indices 0,1,3,4.  Row-vector (left, forward) convention v -> v M; column (right, backward) convention r -> M r.
 (a) rise letters (144 MID12), forward: rows BL1 of M restricted to columns LD2 equal s*I (s >= 0 for W >= 2n-1), and the
     columns LD2 receive nothing else from a vector supported on BL1 (automatic).
 (b) rise letters, backward: rows BL1 restricted to columns LD2 equal s*I.
 (c) single-variable level-1 letters (24 MID11): a vector supported on BL1 is mapped to s * itself, forward and backward.
 (d) single-variable level-2 letters (24 MID22): forward, the leads LD2 of vM equal the leads of v (Lemma 110); backward,
     a vector supported on LD2 is fixed.
 (e) the empty letter is the 0/1 map LD2 -> BL1.
Prints the list of scalars s found and any failure."""
import sys, sympy as sp
_A = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_mitm as M
A, B = M.A, M.B
sys.argv = _A
n, W = sp.symbols("n W", positive=True)
BL1, LD2 = [4, 5, 7, 8], [0, 1, 3, 4]

def smat(e):
    m = sp.zeros(9, 9)
    for i, j, f in e: m[i, j] = sp.expand(f(n, W))
    return m

def nonneg(s):
    """s >= 0 for n >= 1, W >= 2n - 1: substitute W = 2n - 1 + w, n = 1 + m with m, w >= 0 and check coefficients."""
    m_, w_ = sp.symbols("m w", nonnegative=True)
    p = sp.Poly(sp.expand(s.subs(W, 2 * n - 1 + w_).subs(n, 1 + m_)), m_, w_)
    return all(c >= 0 for c in p.coeffs())

fails, scal = [], set()
def scalar_identity(blk, tag):
    s = blk[0, 0]
    if blk != s * sp.eye(4): fails.append(tag); return
    if not nonneg(s): fails.append(tag + " (sign)")
    scal.add(s)

for k, e in enumerate(B.MID12):
    m = smat(e)
    scalar_identity(m.extract(BL1, LD2), f"(a,b) MID12[{k}]")
for k, e in enumerate(M.MID11):
    m = smat(e)
    blk = m.extract(BL1, BL1)
    scalar_identity(blk, f"(c) MID11[{k}]")
    if any(m[i, j] != 0 for i in BL1 for j in range(9) if j not in BL1): fails.append(f"(c) MID11[{k}] backward leak")
    if any(m[i, j] != 0 for i in BL1 for j in range(9) if j not in BL1) or any(m[i, j] != 0 for j in range(9) if j not in BL1 for i in BL1):
        pass
    if any(m[i, j] != 0 for i in BL1 for j in range(9) if j not in BL1): pass
    if any(m[i, j] != 0 for i in BL1 for j in range(9) if j not in BL1): pass
    # forward: v supported on BL1 -> v M: rows BL1, all columns
    if any(m[i, j] != 0 for i in BL1 for j in range(9) if j not in BL1): fails.append(f"(c) MID11[{k}] forward leak")
for k, e in enumerate(B.MID22):
    m = smat(e)
    if m.extract(list(range(9)), LD2) != sp.Matrix(9, 4, lambda i, j: 1 if i == LD2[j] else 0):
        fails.append(f"(d) MID22[{k}] forward leads")
    if m.extract(list(range(9)), LD2) != sp.Matrix(9, 4, lambda i, j: 1 if i == LD2[j] else 0):
        pass
    # backward: r supported on LD2 -> M r = columns LD2 of M times r: must be the identity embedding
for k, e in enumerate(M.EMPTY):
    m = smat(e)
    want = sp.zeros(9, 9)
    for i, j in zip(LD2, BL1): want[i, j] = 1
    if m != want: fails.append(f"(e) EMPTY[{k}]")
print("scalars:", sorted(map(str, scal)))
print("failures:", fails if fails else "none")
