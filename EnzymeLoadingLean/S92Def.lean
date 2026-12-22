/-
  Phase 31: definitions for the dead words of the 48 coupled tails (Proposition S92).
  * extreme coupled U parts (32 of 48): s_f - z² + b x + (b + 1) a z ≥ 0, larger component ≤ (a + 1)(b + 1) x,
    the smaller component ≥ 0 and ≤ the larger one (`extOK1`, Kronecker checks in the box of S91AliveDef);
  * the other 16: a U triangle of the pool {42 base vectors, the 32 extremes, e_f} (`memD`).
-/
import EnzymeLoadingLean.S91AliveDef
import EnzymeLoadingLean.S92Data

set_option Elab.async false

namespace EL.S92
open EL EL.S88 EL.Deriv EL.Kron EL.Tails EL.TailCov EL.Cone EL.S91

def zP : Poly := yW ++ cP 1
def xP : Poly := mulF (yc ++ cP 1) (yW ++ cP 2) ++ cP (-1)
def kxP : Poly := mulF (mulF (ya ++ cP 1) (yb ++ cP 1)) xP
def r2P : Poly := scaleT (-1) (mulF zP zP) ++ mulF yb xP ++ mulF (mulF (yb ++ cP 1) ya) zP

def posA (e : KE) : Bool := boundA e && kronPos SA wA (evZ ptA e)

/-- an extreme coupled U part -/
def extOK1 (q : Nat × Nat × Nat) : Bool :=
  decide (q.2.2 = 1 ∨ q.2.2 = 2) &&
  chkA (.add (.fac 3 kxP) (negE (utT q.1 (q.2.1 / 33) (q.2.1 % 33) q.2.2))) &&
  chkA (.add (utT q.1 (q.2.1 / 33) (q.2.1 % 33) 0) (.fac 3 r2P)) &&
  chkA (.add (utT q.1 (q.2.1 / 33) (q.2.1 % 33) q.2.2) (negE (utT q.1 (q.2.1 / 33) (q.2.1 % 33) (3 - q.2.2)))) &&
  chkA (utT q.1 (q.2.1 / 33) (q.2.1 % 33) (3 - q.2.2))

/-- the pool: 0..41 base vectors, then the extremes, then e_f -/
def poolT (p j : Nat) : KE :=
  if p < 42 then bvT p j
  else if p < 42 + S92Data.extH.length then
    utT (S92Data.extH.getD (p - 42) (0, 0, 0)).1 ((S92Data.extH.getD (p - 42) (0, 0, 0)).2.1 / 33)
      ((S92Data.extH.getD (p - 42) (0, 0, 0)).2.1 % 33) j
  else .fac 3 (cP (if j = 0 then 1 else 0))

def dtriT (t : Nat) : Nat × Nat × Nat × Bool := S92Data.dtris.getD t (0, 0, 0, true)

def dtriOK (t : Nat) : Bool :=
  let q := dtriT t
  posA (orE q.2.2.2 (det3T (poolT q.1) (poolT q.2.1) (poolT q.2.2.1)))

def memD (v : Nat → KE) (t : Nat) : Bool :=
  let q := dtriT t
  decide (t < S92Data.dtris.length) &&
  chkA (orE q.2.2.2 (det3T v (poolT q.2.1) (poolT q.2.2.1))) &&
  chkA (orE q.2.2.2 (det3T (poolT q.1) v (poolT q.2.2.1))) &&
  chkA (orE q.2.2.2 (det3T (poolT q.1) (poolT q.2.1) v))

def coneOK1 (q : Nat × Nat × Nat) : Bool := memD (utT q.1 (q.2.1 / 33) (q.2.1 % 33)) q.2.2

/-- every coupled tail is an extreme or in a pool triangle -/
def deadCover : Bool :=
  (List.range 144).all (fun r => (S91UData.excH.getD r []).all (fun q =>
    q.2 != 0 || S92Data.extH.any (fun a => a.1 == r && a.2.1 == q.1) ||
      S92Data.dconeH.any (fun a => a.1 == r && a.2.1 == q.1)))

end EL.S92
