"""Lemma 110 (level-2 single-variable letters = level-1 dynamics projected on kappa-perp), exact symbolic check.
Level-1 U block of a single-variable letter: (f, e1, e2) -> (f, a f + g e1, b f + g e2)  [rows f, e1, e2 -> columns].
Claim, with kappa = (kt, pt) the leads of a level-2 row and kappa^perp = (-pt, kt):
  KU->KU, PU->PU (every letter):  (kt, pt, kp) -> (kt, pt, g kp + (a, b).kappa^perp)
  C0  KP->KP:                     (kt, pt, kp) -> (-kt, -pt, (W - g) kp - (a, b).kappa^perp)
  FC  KU->KP:                     (kt, pt, kp) -> (kt, pt, g kp + (a, b).kappa^perp + W kt)
  C1  PU->KP:                     (kt, pt, kp) -> (-kt, -pt, -(g kp + (a, b).kappa^perp) + W pt)
  and no other level-2 entries.  Checked for all 28 single-variable middle letters, symbolically in (n, W)."""
import sys
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import sympy as sp
import ksp_l1class as A, ksp_l12class as B
n, W = A.n, A.W
L1, L2 = A.L1, B.L2
def ent(Lt, si, so): return sp.sympify(Lt.get((si, so), 0))
ok_all = True; cnt = 0
for Lt, (vb, ch) in A.LET["mid"]:
    if len(vb) != 1: continue
    kind = vb[0][0]; cnt += 1
    U = L1[0:3]   # (f, e1, e2) of the U phase
    g = ent(Lt, U[1], U[1]); a = ent(Lt, U[0], U[1]); b = ent(Lt, U[0], U[2])
    assert sp.simplify(ent(Lt, U[2], U[2]) - g) == 0
    KU, PU, KP = L2[0:3], L2[3:6], L2[6:9]
    want = {}
    def setrow(src, dst, sgn, extra):
        # src/dst: lists of the three states (kt, pt, kp); returns entries of the linear map
        kt, pt, kp = src; dkt, dpt, dkp = dst
        want[(kt, dkt)] = want.get((kt, dkt), 0) + sgn; want[(pt, dpt)] = want.get((pt, dpt), 0) + sgn
        # kp' = sgn*(g kp + b kt - a pt) + extra
        want[(kp, dkp)] = want.get((kp, dkp), 0) + sgn * g
        want[(kt, dkp)] = want.get((kt, dkp), 0) + sgn * b + extra[0]
        want[(pt, dkp)] = want.get((pt, dkp), 0) - sgn * a + extra[1]
    setrow(KU, KU, 1, (0, 0)); setrow(PU, PU, 1, (0, 0))
    if kind == "C0":
        kt, pt, kp = KP
        want[(kt, kt)] = -1; want[(pt, pt)] = -1; want[(kp, kp)] = W - g; want[(kt, kp)] = -b; want[(pt, kp)] = a
    if kind == "FC": setrow(KU, KP, 1, (W, 0))
    if kind == "C1": setrow(PU, KP, -1, (0, W))
    ok = True
    for si in L2:
        for so in L2:
            if sp.simplify(ent(Lt, si, so) - sp.sympify(want.get((si, so), 0))) != 0: ok = False
    ok_all &= ok
    if not ok: print("MISMATCH", vb, ch)
print(f"{cnt} single-variable middle letters: level-2 blocks = projection formula: {ok_all}")
