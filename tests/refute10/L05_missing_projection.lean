-- Refutation (Phase 10, E): the class value is not the unprojected (1, 19) entry of the product: with
-- F = e₁e₀ᵀ, R = e₀e₀ᵀ, E = e₀e₁₉ᵀ the product has entry 1, the projected class value is 0 (state 0 is not on level 1).
import EnzymeLoadingLean.GenRed
open EL.GenRed EL.PrefixKP
theorem refute : ¬ ∀ F R E : Mt, classValM F [] R E = (F * R * E) 1 19 := by
  intro h
  have h1 := h (Matrix.single 1 0 1) (Matrix.single 0 0 1) (Matrix.single 0 19 1)
  have hP : P11 (Matrix.single (1 : Fin 20) 0 (1 : ℝ)) = 0 := by
    ext x y; simp only [P11, Matrix.zero_apply]; split_ifs with hc
    · simp only [Bool.and_eq_true] at hc
      rw [Matrix.single_apply]; split_ifs with h2
      · obtain ⟨-, rfl⟩ := h2; simp [lev1] at hc
      · rfl
    · rfl
  unfold classValM at h1
  rw [hP] at h1
  simp [Matrix.single_mul_single_same] at h1
