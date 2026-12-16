-- Refutation (Phase 10, E): the generator reduction needs nonnegative combinations: for G with class value 1
-- (F = e₁e₁ᵀ, R = e₁e₁₀ᵀ, E = e₁₀e₁₉ᵀ), the letter −F (not in the cone of {F}) gives a negative class value.
import EnzymeLoadingLean.GenRed
open EL.GenRed EL.PrefixKP
theorem refute : ¬ ∀ F R E : Mt, 0 ≤ classValM F [] R E → 0 ≤ classValM (-F) [] R E := by
  intro h
  have e : ∀ c : ℝ, classValM (c • Matrix.single 1 1 1) [] (Matrix.single 1 10 1) (Matrix.single 10 19 1) = c := by
    intro c
    have h11 : P11 (c • Matrix.single (1 : Fin 20) 1 (1 : ℝ)) = c • Matrix.single 1 1 1 := by
      ext x y
      by_cases hb : (1 : Fin 20) = x ∧ (1 : Fin 20) = y
      · obtain ⟨rfl, rfl⟩ := hb; simp [P11, lev1]
      · simp [P11, Matrix.single_apply, hb]
    have h12 : P12 (Matrix.single (1 : Fin 20) 10 (1 : ℝ)) = Matrix.single 1 10 1 := by
      ext x y
      by_cases hb : (1 : Fin 20) = x ∧ (10 : Fin 20) = y
      · obtain ⟨rfl, rfl⟩ := hb; simp [P12, lev1, l2]
      · simp [P12, Matrix.single_apply, hb]
    have h2e : P2E (Matrix.single (10 : Fin 20) 19 (1 : ℝ)) = Matrix.single 10 19 1 := by
      ext x y
      by_cases hb : (10 : Fin 20) = x ∧ (19 : Fin 20) = y
      · obtain ⟨rfl, rfl⟩ := hb; simp [P2E, l2]
      · simp [P2E, Matrix.single_apply, hb]
    unfold classValM
    rw [h11, h12, h2e]
    simp [Matrix.smul_mul, Matrix.single_mul_single_same]
  have := h ((1 : ℝ) • Matrix.single 1 1 1) (Matrix.single 1 10 1) (Matrix.single 10 19 1) (by rw [e]; norm_num)
  rw [← neg_smul, e] at this
  norm_num at this
