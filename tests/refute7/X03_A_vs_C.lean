-- Refutation (Phase 07, A3): the independent hull C is strictly larger than the correlated set B (only B ⊆ C holds):
-- in B the top form κ is the last form y(T_n); C allows them apart.
import EnzymeLoadingLean.Hull
open EL.Hull EL.Support
theorem refute : ¬ ∀ P : TierPos 1, IndepHull 1 P → Correlated 1 P := by
  intro h
  have hC : IndepHull 1 ⟨fun _ => (0, 0), fun _ => (0, 0), (1, 0)⟩ := ⟨fun _ => by simp [tri], fun _ => by simp [tri], by simp [tri]⟩
  obtain ⟨p, q, θ, -, -, -, e⟩ := h _ hC
  have e1 := congrArg (fun P : TierPos 1 => P.form 1) e
  have e3 := congrArg TierPos.kappa e
  unfold EL.Hull.translate EL.Hull.positions EL.Hull.pos at e1 e3
  simp only [Fin.val_one] at e1 e3
  have := e1.trans e3.symm
  simp at this
