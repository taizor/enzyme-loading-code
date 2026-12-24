/-
  Phase 34: the checks of Step 1 of Proposition S139 (closed words that rise at tier 0, the non-KP terms).

  * Start ratios (`startOK`): for each of the 23 starts, Y₀ = (P₁, P₂) / D with D > 0, D kp = pt P₁ - kt P₂ for the
    KU and PU rows (one ratio for both rows, or one per row for the split starts) and D F₀(u) - u·P ≥ 0 on the 8 rays.
  * The cone of 12 vectors (6 certified vectors of S139Step1Data and their mirrors), triangles (`ctriOK`).
  * The pairs (`pairOK`): the Step 1 vector (t_f, t_U) of a pair (KU and PU parts separately for a split start) lies in
    a triangle of the cone, or has t_U = 0 and t_f ≥ 0.
  All checks are Kronecker checks on Dom(n₀, 1, c, W) (W ≥ 2 (c + 2)(n₀ + 1) + c - 1, `chkA`, `posA`).
-/
import EnzymeLoadingLean.S139U
import EnzymeLoadingLean.S139Step1Data
import EnzymeLoadingLean.S92

set_option Elab.async false

namespace EL.S139
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139D

/-- the start row (state 1 → level 2) of a first letter, n ↦ a = n₀ -/
def fT (i y : Nat) : KE := .fac 0 (entryP (TierDB.firstL.getD i []) 1 y)
/-- the level-2 column (→ final state 19) of a last letter, n ↦ c -/
def gT (k x : Nat) : KE := .fac 2 (entryP (TierDB.lastL.getD k []) x 19)

/-- the Step 1 vector of a pair: part 1 = KU row, part 2 = PU row, part 0 = both -/
def vT (i k part j : Nat) : KE :=
  let ku : Nat → KE := fun j => if j = 0 then .add (.mul (fT i 10) (gT k 10)) (.mul (fT i 11) (gT k 11))
    else if j = 1 then .mul (gT k 12) (fT i 11) else negE (.mul (gT k 12) (fT i 10))
  let pu : Nat → KE := fun j => if j = 0 then .add (.mul (fT i 13) (gT k 13)) (.mul (fT i 14) (gT k 14))
    else if j = 1 then .mul (gT k 15) (fT i 14) else negE (.mul (gT k 15) (fT i 13))
  if part = 1 then ku j else if part = 2 then pu j else .add (ku j) (pu j)

/-! ### the cone -/

def cvD (j : Nat) : UData := cUs.getD (j % 6) ⟨[], [], []⟩

/-- component m of cone vector j (j ≥ 6: the mirror of cone vector j - 6) -/
def cvP (j m : Nat) : Poly :=
  let d := cvD j
  let m' := if j < 6 then m else (if m = 1 then 2 else if m = 2 then 1 else m)
  if m' = 0 then d.sf else if m' = 1 then d.s1 else d.s2

def cvT (j m : Nat) : KE := .fac 3 (cvP j m)

def ctriT (t : Nat) : Nat × Nat × Nat × Bool := ctris.getD t (0, 0, 0, true)

def ctriOK (t : Nat) : Bool :=
  let q := ctriT t
  decide (q.1 < 12) && decide (q.2.1 < 12) && decide (q.2.2.1 < 12) &&
    posA (orE q.2.2.2 (det3T (cvT q.1) (cvT q.2.1) (cvT q.2.2.1)))

def memC (v : Nat → KE) (t : Nat) : Bool :=
  let q := ctriT t
  decide (t < ctris.length) &&
  chkA (orE q.2.2.2 (det3T v (cvT q.2.1) (cvT q.2.2.1))) &&
  chkA (orE q.2.2.2 (det3T (cvT q.1) v (cvT q.2.2.1))) &&
  chkA (orE q.2.2.2 (det3T (cvT q.1) (cvT q.2.1) v))

/-- a part: in triangle t, or (t = 1000) t_U = 0 and t_f ≥ 0 -/
def partOK (v : Nat → KE) (t : Nat) : Bool :=
  if t = 1000 then chkA (v 0) && chkA (v 1) && chkA (negE (v 1)) && chkA (v 2) && chkA (negE (v 2))
  else memC v t

def pairHint (i k : Nat) : Option (Nat × Nat) :=
  match sHint.find? (fun q => q.1 == i && q.2.1 == k) with
  | some q => some (q.2.2.1, q.2.2.2)
  | none => match uHint.find? (fun q => q.1 == i && q.2.1 == k) with
    | some q => some (q.2.2, 0)
    | none => if zHint.any (fun q => q.1 == i && q.2 == k) then some (1000, 0) else none

def pairOK (i k : Nat) : Bool :=
  match pairHint i k with
  | some q => if splitStarts.contains i then partOK (vT i k 1) q.1 && partOK (vT i k 2) q.2
              else partOK (vT i k 0) q.1
  | none => false

/-! ### the start ratios -/

/-- F₀ on the 8 rays: n₀ + 1, n₀ + 1, n₀ + 1, 2 n₀ + 1, n₀, n₀, n₀, 2 n₀ + 1 -/
def F0P (r : Nat) : Poly :=
  if r = 3 ∨ r = 7 then aff 1 2 else if r ≤ 2 then aff 1 1 else aff 0 1

def rayP (r : Nat) (P1 P2 : Poly) : KE :=
  .add (.mul (.fac 3 (cP (EL.Cones.rayZ (Fin.ofNat 8 r)).1)) (.fac 0 P1))
    (.mul (.fac 3 (cP (EL.Cones.rayZ (Fin.ofNat 8 r)).2)) (.fac 0 P2))

/-- a ratio (D, P₁, P₂) of the row (kt, pt, kp) = states (s, s + 1, s + 2) of the start i -/
def ratioOK (i s : Nat) (q : Poly × Poly × Poly) : Bool :=
  let eq : KE := .add (.mul (.fac 0 q.1) (fT i (s + 2)))
    (negE (.add (.mul (fT i (s + 1)) (.fac 0 q.2.1)) (negE (.mul (fT i s) (.fac 0 q.2.2)))))
  posA (.fac 0 q.1) && chkA eq && chkA (negE eq) &&
    (List.range 8).all (fun r => chkA (.add (.mul (.fac 0 q.1) (.fac 0 (F0P r))) (negE (rayP r q.2.1 q.2.2))))

def startOK (i : Nat) : Bool :=
  match rHint.find? (fun q => q.1 == i) with
  | some q => ratioOK i 10 q.2.1 && ratioOK i 13 q.2.2 && (splitStarts.contains i || q.2.1 == q.2.2)
  | none => false

end EL.S139
