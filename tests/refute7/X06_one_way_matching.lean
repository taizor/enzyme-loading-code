-- Refutation (Phase 07, B5): one-way matching does not prove equality: the empty letter matches every stored letter in
-- the direction generated → stored, but `letEq` (both directions) rejects it.
import EnzymeLoadingLean.LGChunks.Defs
open EL.LGen EL.Cone EL.Deriv
def oneWay (V : List (Nat × Nat × EL.Poly)) (D : Ent) : Bool := V.all (fun e => same e.2.2 (entryP D e.1 e.2.1))
theorem refute : ¬ ∀ (V : List (Nat × Nat × EL.Poly)) (D : Ent), oneWay V D = true → letEq V D = true := by
  intro h
  have := h [] (letterOf 1 0) rfl
  revert this; decide +kernel
