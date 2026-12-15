-- Refutation (Phase 07, A5): κ-affinity is not an entrywise property: the product of the Pp coefficients of two form
-- rows of a middle tier has a term of degree 2 in κ (block affinity of the letters comes from the alternation).
import EnzymeLoadingLean.LGChunks.Defs
open EL.LGen
theorem refute : ¬ (kmul (dd 1 0 0) (dd 1 1 0)).all (fun t => degIn [10, 11] t.2 ≤ 1) = true := by decide +kernel
