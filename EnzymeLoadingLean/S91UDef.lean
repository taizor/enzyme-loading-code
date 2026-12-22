/-
  Phase 28: the cone reduction of the U parts of the class that rises at L - 2 (Proposition S91, (C1)): definitions
  and the boolean checks.

  The U part of a tail (r, s, e) (states 1, 2, 3) is Σ_p B_p(r) u_p(s, e) over the three level-2 parts; u_p is a
  Cramer combination of three generator parts of S91KPData (`EL.S91.memOK`).  So the U part is a nonnegative
  combination of the pieces B_p(r) g, and (C1), a family of linear inequalities, follows from (C1) of the pieces.
  A piece of a representative U block is a Cramer combination of three of the 42 base vectors (`memU`); the base
  vectors are the 21 certified base parts and their mirrors.  The tails that use one of the 56 bad pieces (outside the
  cone) with a nonzero coefficient get a triangle of their own U part; the 48 coupled tails are excluded.
-/
import EnzymeLoadingLean.S91KPDef
import EnzymeLoadingLean.S91UData

namespace EL.S91
open EL EL.S88 EL.Deriv EL.Kron EL.Tails EL.TailCov EL.Cone

/-- the Kronecker box of the U checks: exponents < 9, coefficient sums < 2^45 -/
def SU : Nat := 9
def wU : Nat := 46
def ptU : Nat → Nat → Int := fun t j => evalZ (Xk SU wU) ((img t).getD j one)
def boundU (e : KE) : Bool := (List.range 4).all (fun v => decide (dgV img e v < SU)) && decide (nA img e < 2 ^ (wU - 1))
def chkU (e : KE) : Bool := boundU e && kronOK SU wU (evZ ptU e)
def posU (e : KE) : Bool := boundU e && kronPos SU wU (evZ ptU e)

/-- the Kronecker box of the tail checks: exponents < 8, coefficient sums < 2^41 -/
def ST : Nat := 8
def wT : Nat := 42
def ptT : Nat → Nat → Int := fun t j => evalZ (Xk ST wT) ((img t).getD j one)
def boundT (e : KE) : Bool := (List.range 4).all (fun v => decide (dgV img e v < ST)) && decide (nA img e < 2 ^ (wT - 1))
def chkT (e : KE) : Bool := boundT e && kronOK ST wT (evZ ptT e)

/-- base vector i, entry j (in a, b, c, W: tier 3) -/
def bvP (i j : Nat) : Poly := (S91UData.baseV.getD i []).getD j []
def bvT (i j : Nat) : KE := .fac 3 (bvP i j)

/-- entry (i, j) of the U block of part p of rise r (rows: states 1, 2, 3) -/
def ubE (r p i j : Nat) : Poly := entryP (rL r) (1 + i) (10 + 3 * p + j)

/-- the piece B_p(r) g, entry i -/
def pcT (r p g i : Nat) : KE := sumE [0, 1, 2] (fun j => .mul (.fac 0 (ubE r p i j)) (gT p g j))

/-- the U part of the tail (r, s, e), entry i -/
def utT (r s e i : Nat) : KE := sumE lev2 (fun m => .mul (.fac 0 (entryP (rL r) (1 + i) m)) (v2T s e m))

def utriT (t : Nat) : Nat × Nat × Nat × Bool := S91UData.utris.getD t (0, 0, 0, true)

/-- a U triangle: its determinant (with the orientation) is positive -/
def utriOK (t : Nat) : Bool :=
  let q := utriT t
  posU (orE q.2.2.2 (det3T (bvT q.1) (bvT q.2.1) (bvT q.2.2.1)))

/-- membership of a vector in U triangle t: the three Cramer numerators (with the orientation) are ≥ 0 -/
def memU (chk : KE → Bool) (v : Nat → KE) (t : Nat) : Bool :=
  let q := utriT t
  decide (t < S91UData.utris.length) &&
  chk (orE q.2.2.2 (det3T v (bvT q.2.1) (bvT q.2.2.1))) &&
  chk (orE q.2.2.2 (det3T (bvT q.1) v (bvT q.2.2.1))) &&
  chk (orE q.2.2.2 (det3T (bvT q.1) (bvT q.2.1) v))

/-- the piece table entry (part p, representative rise r', generator g): U triangle + 1, or 0 -/
def pt (p r' g : Nat) : Nat := ((S91UData.ptab.getD p []).getD r' []).getD g 0

/-- the pieces of rise r' and part p: each nonzero entry is the U triangle of its piece -/
def piecesOK (p r' : Nat) : Bool :=
  (List.range 14).all (fun g => pt p r' g == 0 || memU chkU (pcT r' p g) (pt p r' g - 1))

/-- the U block of part p of rise r is zero or that of a representative -/
def urepOK (r : Nat) : Bool :=
  (List.range 3).all (fun p =>
    match (S91UData.urepH.getD r []).getD p none with
    | none => (List.range 3).all (fun i => (List.range 3).all (fun j => isZ (ubE r p i j)))
    | some r' => (List.range 3).all (fun i => (List.range 3).all (fun j => same (ubE r p i j) (ubE r' p i j))))

/-- a part triangle of the U route (part, i, j, k, orientation) of generator parts of S91KPData -/
def ptriT (t : Nat) : Nat × Nat × Nat × Nat × Bool := S91UData.ptris.getD t (0, 0, 0, 0, true)

/-- a part triangle: its determinant (with the orientation) is positive -/
def ptriOK (t : Nat) : Bool :=
  let q := ptriT t
  posE (orE q.2.2.2.2 (det3T (gT q.1 q.2.1) (gT q.1 q.2.2.1) (gT q.1 q.2.2.2.1)))

/-- membership of the part p of (s, e) in part triangle t: the three Cramer numerators are ≥ 0 -/
def pmemOK1 (s e p t : Nat) : Bool :=
  let q := ptriT t
  decide (t < S91UData.ptris.length) && decide (q.1 = p) &&
  chkE (orE q.2.2.2.2 (det3T (uT s e p) (gT p q.2.2.1) (gT p q.2.2.2.1))) &&
  chkE (orE q.2.2.2.2 (det3T (gT p q.2.1) (uT s e p) (gT p q.2.2.2.1))) &&
  chkE (orE q.2.2.2.2 (det3T (gT p q.2.1) (gT p q.2.2.1) (uT s e p)))

def pmemOK (s e : Nat) : Bool :=
  (List.range 3).all (fun p => pmemOK1 s e p ((S91UData.pmemH.getD (33 * s + e) []).getD p 0))

/-- the Cramer numerator of vertex position v of the part triangle of (s, e, p), with the orientation -/
def numT (s e p v : Nat) : KE :=
  let q := ptriT ((S91UData.pmemH.getD (33 * s + e) []).getD p 0)
  if v = 0 then orE q.2.2.2.2 (det3T (uT s e p) (gT p q.2.2.1) (gT p q.2.2.2.1))
  else if v = 1 then orE q.2.2.2.2 (det3T (gT p q.2.1) (uT s e p) (gT p q.2.2.2.1))
  else orE q.2.2.2.2 (det3T (gT p q.2.1) (gT p q.2.2.1) (uT s e p))

/-- the generator at vertex position v of a part triangle t -/
def vtxT (t v : Nat) : Nat :=
  let q := ptriT t
  if v = 0 then q.2.1 else if v = 1 then q.2.2.1 else q.2.2.2.1

/-- the pieces route of a tail, given its row of part triangles (pmemH) and of zero numerators (zH), and for each part
the U representative of the rise and its row of the piece table: every vertex of a part triangle has a piece with a
U triangle, or a zero Cramer numerator -/
def routeRow (ur : List (Option Nat)) (prow : List (List Nat)) (mrow zrow : List Nat) : Bool :=
  (List.range 3).all (fun p =>
    match ur.getD p none with
    | none => true
    | some _ => (List.range 3).all (fun v =>
        (prow.getD p []).getD (vtxT (mrow.getD p 0) v) 0 != 0 || (3 * p + v) ∈ zrow))

/-- the rows of the piece table of rise r -/
def prowOf (r : Nat) : List (List Nat) :=
  (List.range 3).map (fun p => match (S91UData.urepH.getD r []).getD p none with
    | none => []
    | some r' => (S91UData.ptab.getD p []).getD r' [])

/-- the zero numerators of the list are zero: the negated numerator also passes the test -/
def zeroOK (k : Nat) : Bool :=
  (S91UData.zH.getD k []).all (fun c => decide (c < 9) && chkE (negE (numT (k / 33) (k % 33) (c / 3) (c % 3))))

/-- an exceptional tail: coupled (h = 0) or its U part in U triangle h - 1 -/
def excOK (r k h : Nat) : Bool := h == 0 || memU chkU (utT r (k / 33) (k % 33)) (h - 1)

/-- the walk over the tails k = 33 s + e of rise r, along pmemH, zH and the sorted exceptions -/
def walk (xo : Nat → Nat → Bool) (ur : List (Option Nat)) (prow : List (List Nat)) :
    List (List Nat) → List (List Nat) → List (Nat × Nat) → Nat → Bool
  | m :: ms, z :: zs, ex, k =>
    match ex with
    | (k', h) :: rest =>
      if k' == k then xo k h && walk xo ur prow ms zs rest (k + 1)
      else routeRow ur prow m z && walk xo ur prow ms zs ex (k + 1)
    | [] => routeRow ur prow m z && walk xo ur prow ms zs [] (k + 1)
  | _, _, _, _ => true

/-- the pieces route of every tail of rise r outside its list of exceptions -/
def tailsRoute (r : Nat) : Bool :=
  walk (fun _ _ => true) (S91UData.urepH.getD r []) (prowOf r) S91UData.pmemH S91UData.zH (S91UData.excH.getD r []) 0

/-- the exceptional tails of rise r -/
def excAllR (r : Nat) : Bool := (S91UData.excH.getD r []).all (fun q => excOK r q.1 q.2)

/-- the coupled tails (excluded) -/
def coupled (r s e : Nat) : Prop := (33 * s + e, 0) ∈ S91UData.excH.getD r []

end EL.S91
