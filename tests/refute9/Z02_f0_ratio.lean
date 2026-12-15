-- Refutation (Phase 09, A2/B4): not every first letter has f = 1: the u_K letter (first-039) has no U row, so the
-- ratio form (1, y) must not be applied to f = 0 prefixes.
import EnzymeLoadingLean.PrefixKP
open EL EL.S88 EL.Deriv
theorem refute : ¬ ∀ F ∈ TierDB.firstL, ∀ n W : ℝ, ev F n W 1 1 = 1 := by
  intro h
  have hz : isZ (entryP (TierDB.firstL.getD 39 []) 1 1) = true := by decide +kernel
  have hm : TierDB.firstL.getD 39 [] ∈ TierDB.firstL := by
    rw [List.getD_eq_getElem _ _ (by decide +kernel)]; exact List.getElem_mem _
  have := h _ hm 1 1
  unfold ev at this; rw [isZ_sound _ _ hz] at this; norm_num at this
