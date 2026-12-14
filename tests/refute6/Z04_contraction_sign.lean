-- Refutation (Phase 06): only the leading (smallest) element is contracted without sign: contracting cur = 1 from
-- {prev, cur} has sign -1.
import EnzymeLoadingLean.Transfer20
open EL.Transfer
theorem refute : ¬ ∀ I : Finset (Fin 4), 1 ∈ I → wedgeSign {1} (I.erase 1) = 1 := by decide
