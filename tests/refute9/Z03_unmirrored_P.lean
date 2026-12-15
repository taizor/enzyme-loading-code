-- Refutation (Phase 09, A4): the P row is a K row only after the mirror (p, q₁, q₂) ↦ (p, q₂, q₁): the unmirrored
-- P rows are not all K rows of the representatives.
import EnzymeLoadingLean.TailKP
open EL.TailCov
theorem refute : ¬ ((List.range 2907).all (fun k => gd EL.TailData.pOfC k 0 == 0 ||
    [(ct k).getD 6 [], (ct k).getD 7 [], (ct k).getD 8 []] == krow (gd EL.TailData.kRepC (gd EL.TailData.pOfC k 0 - 1) 0))) = true := by
  decide +kernel
