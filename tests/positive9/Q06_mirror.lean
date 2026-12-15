-- Positive (Phase 09): with the mirror, every nonzero P row is a K row of a representative (counterpart of Z03).
import EnzymeLoadingLean.TailKP
open EL.TailCov
example : (List.range 2907).all (fun k => gd EL.TailData.pOfC k 0 == 0 ||
    mirP k == krow (gd EL.TailData.kRepC (gd EL.TailData.pOfC k 0 - 1) 0)) = true := by decide +kernel
