-- Refutation (Phase 11 continued, split): the nine subdomains b, c ∈ {1, 2, ≥ 3} cover only integer sizes;
-- b = 3/2 fits none of them (INTEGER-PATH-ASSEMBLY: the integer specialization is necessary for this route).
import EnzymeLoadingLean.ULowGAll
open EL.ULowG
theorem refute : ¬ ∀ b c : ℝ, 1 ≤ b → 1 ≤ c → ∃ s ∈ splitSpecs, Fits s b c := by
  intro h
  obtain ⟨s, hs, hf⟩ := h (3 / 2) 1 (by norm_num) le_rfl
  simp only [splitSpecs, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Fits] at hf <;> norm_num at hf
