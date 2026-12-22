/-
  Phase 30: definitions for the alive words of the 48 coupled tails of the class that rises at L - 2 (Proposition S92,
  alive part).  For a coupled tail and a side (K: rows 4, 5, 6; P mirrored: rows 7, 9, 8) the alive vector is
  (Ka t₁ + k₁ Dz - s₁ s_c Ka - s₂ k₂ Q, Ka t₂, Ka t₃); it lies in a U triangle of the 42 base vectors (checked
  Cramer numerators), so it satisfies (C1) without any new certificate.
-/
import EnzymeLoadingLean.S91UDef
import EnzymeLoadingLean.S91AliveData

set_option Elab.async false

namespace EL.S91
open EL EL.S88 EL.Deriv EL.Kron EL.Tails EL.TailCov EL.Cone

/-- the Kronecker box of the alive vectors -/
def SA : Nat := 11
def wA : Nat := 56
def ptA : Nat → Nat → Int := fun t j => evalZ (Xk SA wA) ((img t).getD j one)
def boundA (e : KE) : Bool := (List.range 4).all (fun v => decide (dgV img e v < SA)) && decide (nA img e < 2 ^ (wA - 1))
def chkA (e : KE) : Bool := boundA e && kronOK SA wA (evZ ptA e)

/-- entry x of the tail (r, s, e) (x = 1, ..., 9) -/
def trT (r s e x : Nat) : KE := sumE lev2 (fun m => .mul (.fac 0 (entryP (rL r) x m)) (v2T s e m))

/-- the side expression k₁ Dz - s₁ s_c Ka - s₂ k₂ Q of a side of the tail -/
def sideT (r s e side : Nat) (s1 s2 : Int) : KE :=
  .add (.mul (trT r s e (rowX side 1)) (.fac 3 dzP))
    (.add (.mul (.fac 3 (cP (-s1))) (.mul (trT r s e (rowX side 0)) (.fac 3 kaP)))
      (.mul (.fac 3 (cP (-s2))) (.mul (trT r s e (rowX side 2)) (.fac 3 qP))))

/-- the alive vector -/
def avT (r s e side : Nat) (s1 s2 : Int) (j : Nat) : KE :=
  if j = 0 then .add (.mul (.fac 3 kaP) (trT r s e 1)) (sideT r s e side s1 s2)
  else .mul (.fac 3 kaP) (trT r s e (1 + j))

def atriT (t : Nat) : Nat × Nat × Nat × Bool := S91AliveData.atris.getD t (0, 0, 0, true)

/-- an alive U triangle: its determinant (with the orientation) is positive -/
def atriOK (t : Nat) : Bool :=
  let q := atriT t
  posU (orE q.2.2.2 (det3T (bvT q.1) (bvT q.2.1) (bvT q.2.2.1)))

/-- membership in alive U triangle t -/
def memA (v : Nat → KE) (t : Nat) : Bool :=
  let q := atriT t
  decide (t < S91AliveData.atris.length) &&
  chkA (orE q.2.2.2 (det3T v (bvT q.2.1) (bvT q.2.2.1))) &&
  chkA (orE q.2.2.2 (det3T (bvT q.1) v (bvT q.2.2.1))) &&
  chkA (orE q.2.2.2 (det3T (bvT q.1) (bvT q.2.1) v))

/-- a side of a coupled tail: k₁ Dz ∓ k₂ Q ≥ 0 and the four alive vectors in their U triangles -/
def aliveOK1 (r k side : Nat) (tl : List Nat) : Bool :=
  chkA (sideT r (k / 33) (k % 33) side 0 1) && chkA (sideT r (k / 33) (k % 33) side 0 (-1)) &&
  (List.range 4).all (fun i => memA (avT r (k / 33) (k % 33) side (signs.getD i (0, 0)).1 (signs.getD i (0, 0)).2)
    (tl.getD i 0))

def aliveOK (q : Nat × Nat × List Nat × List Nat) : Bool := aliveOK1 q.1 q.2.1 0 q.2.2.1 && aliveOK1 q.1 q.2.1 1 q.2.2.2

/-- every coupled tail of the exceptional lists has an alive entry -/
def aliveCover : Bool :=
  (List.range 144).all (fun r => (S91UData.excH.getD r []).all (fun q =>
    q.2 != 0 || S91AliveData.aliveH.any (fun a => a.1 == r && a.2.1 == q.1)))

end EL.S91
