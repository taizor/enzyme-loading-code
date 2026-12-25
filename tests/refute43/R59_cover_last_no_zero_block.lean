-- Refutation (Phase 43): the list of S137 alone does not contain every generator of the last letters.
import EnzymeLoadingLean.ClosedAll
open EL.Cone
theorem refute : ¬ (gensOf 2).all (fun g => EL.S92.genL1.contains g) = true := by decide +kernel
