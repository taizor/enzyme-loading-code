"""Lemma 111 (intertwiner): for kappa = (k1, k2) and kappa^perp = (-k2, k1) define, on level-1 row vectors
(f, e1, e2 | c, d1, d2 | p, q1, q2)  (U, K, P rows):
  Pi^P_kappa:  KU row = (f kappa, kappa^perp.e),   KP row = (p kappa, kappa^perp.q)       (uses the U and P rows)
  Pi^K_kappa:  PU row = (f kappa, kappa^perp.e),   KP row = -(c kappa, kappa^perp.d)      (uses the U and K rows)
Claim: Pi(v M1) = Pi(v) M2 for every single-variable middle letter (M1, M2 its level-1 and level-2 blocks), symbolic."""
import sys
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import sympy as sp
import ksp_l1class as A, ksp_l12class as B
L1, L2 = A.L1, B.L2
k1, k2 = sp.symbols("k1 k2"); v = sp.symbols("v0:9")
def M(Lt, rows, cols): return sp.Matrix(9, 9, lambda i, j: sp.sympify(Lt.get((rows[i], cols[j]), 0)))
def PiP(x): return sp.Matrix([[x[0] * k1, x[0] * k2, -k2 * x[1] + k1 * x[2], 0, 0, 0, x[6] * k1, x[6] * k2, -k2 * x[7] + k1 * x[8]]])
def PiK(x): return sp.Matrix([[0, 0, 0, x[0] * k1, x[0] * k2, -k2 * x[1] + k1 * x[2], -x[3] * k1, -x[3] * k2, -(-k2 * x[4] + k1 * x[5])]])
ok = True; cnt = 0
for Lt, (vb, ch) in A.LET["mid"]:
    if len(vb) != 1: continue
    cnt += 1; M1 = M(Lt, L1, L1); M2 = M(Lt, L2, L2); x = sp.Matrix([list(v)])
    for Pi in (PiP, PiK):
        d = (Pi(list(x * M1)) - Pi(list(x)) * M2).applyfunc(sp.expand)
        if any(e != 0 for e in d): ok = False; print("MISMATCH", vb, ch, Pi.__name__)
print(f"{cnt} single-variable middle letters, Pi^P and Pi^K: Pi(v M1) = Pi(v) M2 identically in (v, kappa, n, W): {ok}")
