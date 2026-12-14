/-
  The statement side for one U-part certificate of Theorem S88 (Online Resource 1, v2.31), written by hand.

  Source of the transcription: the v2.31 independent verifier, review/lib/uparts.py (`forms`, `pieces`, `tofl`)
  and review/verifiers/verify_s88.py (`lvl2`, `u_ok`), which transcribe Proposition S91 / Theorem S88 of the paper
  (notes/U_PARTS.md, notes/S88.md).  Nothing here is generated; the converter's output is used only for data
  (multipliers) and for an independent cross-check (`sameExpr`) against the verifier library.

  Region variables, all >= 0 (uparts.py header):
    x0 = A, x1 = B, x2 = C   with  n_{L-2} = 1 + A, n_{L-1} = 1 + B, n_L = 1 + C,
    x3 = N0 with n_0 = 1 + N0,  x4 = S0, x5 = S1 (the odd and even weighted sums up to T = L - 3),
    x6 = w  with  z = W + 1 = beta_{L-1} + w.
-/
import EnzymeLoadingLean.PolyCert

namespace EL.S88
open Expr

def A : Expr := var 0
def B : Expr := var 1
def C : Expr := var 2
def N0 : Expr := var 3
def S0 : Expr := var 4
def S1 : Expr := var 5
def w : Expr := var 6

/-- Rule forms and the constraints `G >= 0` (valid for `W >= W*`; Theorem 25 forms, S113-WSTAR), as in
`uparts.forms(fa, fb, fc, todd)`.  Returns `(Pp, Xp, Zp, fW, G)` with `fW = z - 1 = W`. -/
def forms (fa fb fc : Expr) (todd : Bool) : Expr × Expr × Expr × Expr × List Expr :=
  let n0 := 1 + N0
  let Pi := 1 + S0 + S1
  let Pp := (n0 + 1) * Pi
  let Xp := Pp + S0
  let Zp := n0 * Pi + S1
  let d1 := (fa + 1) * S0 + (if todd then 1 else fa)
  let bL1 := fb * ((fa + 1) * Pp * (fc + 2) + fc * d1)
  let dL1 := 2 * fb * (fa + 1) * Pp
  let d2 := S0 + (if todd then 0 else 1)
  let bL2 := fa * ((Pp - d2) * (fb + 1) * (fc + 2) + 2 * d2 * (fb + 1) * (fc + 1)) + fb * (fc + 1)
  let Spar := if todd then S0 else S1
  let Soth := if todd then S1 else S0
  let b0 := n0 * Pi * (fa + 1) * (fb + 1) * (fc + 2) + (fa + 1) * (fb + 1) * ((fc + 1) * Spar + Soth)
    + fa * (fb + 1) + fb * (fc + 1)
  let e := (fb + 1) * (fa + 1) * S0 + fb
  let X := (fa + 1) * Xp + fa
  let Z := (fa + 1) * Zp
  let bL := if todd then (fc + 1) * (fb + 1) * ((fa + 1) * Zp + fa) + fc * (2 * e + 1)
            else fc * (fb + 1) * X + Z + fc
  let bmd := if todd then bL - (fb + 1) * ((fa + 1) * Zp + fa)
             else Z * fc * (fb - 1) + 2 * fb * fc * (X - (fa + 1) * Pp) + fb * fc
  let z := bL1 + w
  let G := [z * z - bL1 * (z + 1) + dL1, z * z - bL * z - bmd,
            z - bL2, w * (z - bL2), z * (z - bL2),
            z - b0, w * (z - b0), z * (z - b0),
            z - bL, w * (z - bL), z * (z - bL)]
  (Pp, Xp, Zp, z - 1, G)

/-- `lvl2` of verify_s88.py: X, Z, Pi at the tier L - 2 and the parity of that tier. -/
def lvl2 (Pp Xp Zp fa : Expr) (todd : Bool) : Expr × Expr × Expr × Bool :=
  ((fa + 1) * Xp + (if todd then 0 else fa), (fa + 1) * Zp + (if todd then fa else 0), (fa + 1) * Pp, !todd)

/-- `sgn s d` is `d` for `s = true` (+1) and `-d` for `s = false` (-1). -/
def sgn (s : Bool) (d : Expr) : Expr := if s then d else -d

/-- One of the 8 closed pieces of `uparts.pieces(d1, d2, Xp, Zp, Pp, par)` (PREM-SIDED, DIAG):
index k = 4 * [s1 = -1] + 2 * [s2 = -1] + big.  Returns (bound of h_T, piece constraints). `par = true` is 1. -/
def piece (d1 d2 Xp Zp Pp : Expr) (par : Bool) (s1 s2 : Bool) (big : Bool) : Expr × List Expr :=
  let m1 := sgn s1 d1
  let m2 := sgn s2 d2
  let M := if big then m2 else m1
  let m := if big then m1 else m2
  let bnd :=
    if s1 != s2 then
      let cbPos := if big then s2 else s1
      let larger := if par then !cbPos else cbPos
      if larger then Xp * M + Zp * m else (Xp - 1) * M + (Zp + 1) * m
    else
      let larger := if par then !s1 else s1
      (M - m) * (if larger then Xp else Xp - 1) + m * (Pp - 1)
  (bnd, [m1, m2, M - m])

def pieceOfIndex (d1 d2 Xp Zp Pp : Expr) (par : Bool) (k : Nat) : Expr × List Expr :=
  piece d1 d2 Xp Zp Pp par (k / 4 == 0) ((k / 2) % 2 == 0) (k % 2 == 1)

/-- The statement for parity `todd` and piece `k` of a U part `u(a, b, c, W) = (sf, s1, s2)`:
target `sf - bnd` and hypotheses `G ++ pc`, on the base domain a = 1 + A, b = 1 + B, c = 1 + C (`u_ok`, mode base). -/
def stmt (u : Expr → Expr → Expr → Expr → Expr × Expr × Expr) (todd : Bool) (k : Nat) : Expr × List Expr :=
  let fa := 1 + A
  let fb := 1 + B
  let fc := 1 + C
  match forms fa fb fc todd with
  | (Pp, Xp, Zp, fW, G) =>
    match u fa fb fc fW with
    | (sf, s1, s2) =>
      match lvl2 Pp Xp Zp fa todd with
      | (X2, Z2, P2, par2) =>
        match pieceOfIndex (-s1) (-s2) X2 Z2 P2 par2 k with
        | (bnd, pc) => (sf - bnd, G ++ pc)

end EL.S88
