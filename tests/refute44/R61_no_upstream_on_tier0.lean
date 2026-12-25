-- Refutation (Phase 44): tier 0 has no complex with an upstream kinase (route 0).
import EnzymeLoadingLean.CascadeNet
open EL.Cascade
theorem refute : ¬ decide ((⟨0, 0, 0⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ cset 3 (fun _ => 1)) = true := by decide +kernel
