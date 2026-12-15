-- Refutation (Phase 07, B3): with the carrier column of a doubled complex dropped, the generated middle letters of monomial 11 no longer agree with the
-- stored letters (the undamaged generator agrees: positive7/P7_generator_undamaged).
import EnzymeLoadingLean.LGChunks.Defs
open EL EL.LGen EL.Cone
/-- the generator with a damage: 1 = carrier column dropped, 2 = wedge sign always +1, 3 = carrier factor W dropped -/
def colsD (dmg typ k i : Nat) : List Col :=
  let cs := cols typ k i
  if dmg = 1 then cs.take 1 else if dmg = 3 then cs.map (fun c => ⟨c.law, c.row, 0⟩) else cs
def wedgeRowD (dmg : Nat) (cur : List KPoly) (v : List (Nat × KPoly)) : List KPoly :=
  (List.range 16).map (fun m => v.foldr (fun t acc =>
    if m.testBit t.1 then padd (kmul (scal (if dmg = 2 then 1 else sgn (m - 2 ^ t.1) t.1) (cur.getD (m - 2 ^ t.1) [])) t.2) acc
    else acc) [])
def choicesD (dmg typ : Nat) (vl : List (Nat × Nat)) : List (List Col) :=
  (prodL ((vl.zipIdx).map (fun q =>
    let cs := colsD dmg typ q.1.1 q.2
    if q.1.2 = 2 then [cs] else cs.map (fun c => [c])))).map List.flatten
def symLetterD (dmg typ : Nat) (vl : List (Nat × Nat)) : List (Nat × Nat × KPoly) :=
  let ws := (choicesD dmg typ vl).map (fun ch =>
    (ch.foldl (fun acc c => wedgeLaw acc c.law) unitL, ch.foldl (fun acc c => wedgeRowD dmg acc c.row) unitR,
      wpow (ch.foldr (fun c a => c.fac + a) 0)))
  (insOf typ).flatMap (fun s =>
    let row := collect (ws.flatMap (fun w => contrib typ s w.1 w.2.1 w.2.2))
    ((List.range 20).zip row).filterMap (fun q => if q.2.isEmpty then none else some (s, q.1, q.2)))
def checkMonD (dmg t : Nat) (q : List (Nat × Nat) × List Nat) : Bool :=
  let L := symLetterD dmg t q.1
  let Vs := if L.isEmpty then [] else
    let us := usedGroups t q.1 L
    (prodL (us.map (fun _ => corners t))).map (fun ch => vertexLetter (us.zip ch |>.flatMap (fun q => q.1.zip q.2)) L)
  Vs.length == q.2.length &&
    (Vs.zip q.2).all (fun r => if r.2 == 0 then r.1.isEmpty else (r.2 ≤ cntOf t && letEq r.1 (letterOf t (r.2 - 1))))
theorem refute : ¬ checkMonD 1 1 ((pairs 1).getD 11 ([], [])) = true := by decide +kernel
