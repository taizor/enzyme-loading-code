-- Refutation (Phase 37): the shift directions of the entries are not interchangeable: with (1, 0) for FC and (0, 1)
-- for C1 the check of the shifted maps fails.
import EnzymeLoadingLean.S139DeadInv
open EL.S139 EL.S92 EL.PrefixKP EL.S88
def swappedOK : Bool := (List.range 728).all (fun i => match midHint.lookup i with
  | some q => (q.2 != 2 || decide (subA (dOf q.1) ∈ xMaps)) && (q.2 != 1 || decide (subB (dOf q.1) ∈ xMaps))
  | none => true)
theorem refute : ¬ swappedOK = true := by decide +kernel
