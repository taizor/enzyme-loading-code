-- Refutation (Phase 07, A2): the translation is c = Σ q_i; with the wrong sign (c = Σ p_i) a form leaves nΔ₁
-- (n = 1, p₀ = (1, 0), q₀ = 0: y(T₁) + p₀ = (2, 0)).
import EnzymeLoadingLean.Hull
open EL.Hull EL.Support
theorem refute : ¬ ∀ p q : ℕ → Row, (∀ i, tri 1 (p i)) → (∀ i, tri 1 (q i)) →
    tri 1 (pos (fun i => p i - q i) 1 + ∑ i ∈ Finset.range 1, p i) := by
  intro h
  have := h (fun _ => (1, 0)) (fun _ => (0, 0)) (fun _ => by simp [tri]) (fun _ => by simp [tri])
  simp [tri, pos] at this; norm_num at this
