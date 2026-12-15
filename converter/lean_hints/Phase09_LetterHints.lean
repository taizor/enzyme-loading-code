-- Phase 09: hint generators (run with `lake env lean`); the hints are pasted into PrefixKP.lean and U44.lean and checked by the kernel.
import EnzymeLoadingLean.Derivation
open EL EL.S88 EL.Deriv EL.Letters
def Wp : Poly := [(1, [0, 1])]
def gP (d : LData) : Poly := aff d.gc d.gn
def aP (d : LData) : Poly := aff d.ac d.an
def bP (d : LData) : Poly := aff d.bc d.bn
def spec (d : LData) : Nat → List (Nat × Nat × Poly)
  | 0 => [(4,4,cst (-1)),(4,5,pneg (aP d)),(4,6,pneg (bP d)),(5,5,Wp ++ pneg (gP d)),(6,6,Wp ++ pneg (gP d)),
          (7,7,cst (-1)),(7,8,pneg (aP d)),(7,9,pneg (bP d)),(8,8,Wp ++ pneg (gP d)),(9,9,Wp ++ pneg (gP d))]
  | 1 => [(1,4,cst 1),(1,5,Wp ++ aP d),(1,6,bP d),(2,5,gP d),(3,6,gP d)]
  | 2 => [(1,7,cst 1),(1,8,aP d),(1,9,Wp ++ bP d),(2,8,gP d),(3,9,gP d)]
  | _ => []
def pairsR : List (Nat × Nat) := ((List.range' 1 9).flatMap (fun x => (List.range' 1 9).map (fun y => (x, y)))).filter (fun q => 4 ≤ q.1 || 4 ≤ q.2)
def blockIs (M : Ent) (sp : List (Nat × Nat × Poly)) : Bool :=
  pairsR.all (fun q => match sp.find? (fun e => e.1 == q.1 && e.2.1 == q.2) with
    | some e => same (entryP M q.1 q.2) e.2.2
    | none => isZ (entryP M q.1 q.2))
def lev1 (s : Nat) : Bool := 1 ≤ s && s ≤ 9
def lev11Zero (M : Ent) : Bool := M.all (fun e => !(lev1 e.1 && lev1 e.2.1))
def hintOf (M : Ent) : Nat × Nat :=
  if lev11Zero M then (99, 99) else
  match (List.range 37).find? (fun i => dataMatch M (letterData.getD i ⟨0,0,0,0,0,0⟩)) with
  | none => (77, 77)
  | some i => match [0,1,2,3].find? (fun s => blockIs M (spec (letterData.getD i ⟨0,0,0,0,0,0⟩) s)) with
    | some s => (i, s) | none => (i, 66)
#eval toString ((TierDB.midL.zipIdx.filter (fun q => (hintOf q.1).1 != 99)).map (fun q => (q.2, hintOf q.1)))
def fspec (p1 p2 : Poly) : Nat → List (Nat × Poly)
  | 0 => [(1, cst 1), (2, p1), (3, p2)]
  | 1 => [(1, cst 1), (2, p1), (3, p2), (4, cst 1), (5, Wp ++ p1), (6, p2)]
  | 2 => [(1, cst 1), (2, p1), (3, p2), (7, cst 1), (8, p1), (9, Wp ++ p2)]
  | 3 => [(5, cst 1)]
  | 4 => [(9, cst 1)]
  | _ => []
def rowIs (F : Ent) (sp : List (Nat × Poly)) : Bool :=
  (List.range' 1 9).all (fun y => match sp.find? (fun e => e.1 == y) with
    | some e => same (entryP F 1 y) e.2 | none => isZ (entryP F 1 y))
def fhint (F : Ent) : Nat × Nat :=
  match (List.range 6).find? (fun s => s ≥ 3 && rowIs F (fspec [] [] s)) with
  | some s => (s, 0)
  | none => match (List.range 9).find? (fun i => [0,1,2].any (fun s => rowIs F (fspec (ptsP.getD i ([],[])).1 (ptsP.getD i ([],[])).2 s))) with
    | some i => ((List.range 3).find? (fun s => rowIs F (fspec (ptsP.getD i ([],[])).1 (ptsP.getD i ([],[])).2 s)) |>.getD 9, i)
    | none => (88, 88)
#eval toString (TierDB.firstL.map fhint)
