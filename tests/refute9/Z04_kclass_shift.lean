-- Refutation (Phase 09, A4): a wrong K class index (shifted by one) is not the class of its representative.
import EnzymeLoadingLean.TailMisc
open EL.TailCov
theorem refute : ¬ ((List.range 1178).all (fun j => gd EL.TailData.kOfC (gd EL.TailData.kRepC j 0) 0 == j + 2)) = true := by
  decide +kernel
