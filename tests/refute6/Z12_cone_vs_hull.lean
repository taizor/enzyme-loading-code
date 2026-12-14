-- Refutation (Phase 06): a cone combination is not a convex combination: 2 · v leaves the hull, so cone inclusion alone
-- does not bound the support function (the weights must sum to 1, or be normalized).
import EnzymeLoadingLean.SupportFn
open EL.Support
theorem refute : ¬ ∀ (H : Finset Row) (hH : H.Nonempty) (v : Row), v ∈ H → ∀ c : ℝ, 0 ≤ c → ∀ u : Row,
    ip u (c • v) ≤ h H hH u := by
  intro hc
  have h1 := hc {(1, 0)} ⟨(1, 0), by simp⟩ (1, 0) (by simp) 2 (by norm_num) (1, 0)
  have h2 : h {((1 : ℝ), (0 : ℝ))} ⟨(1, 0), by simp⟩ (1, 0) ≤ 1 := by
    apply h_le; intro p hp; simp at hp; subst hp; simp [ip]
  simp [ip] at h1; linarith
