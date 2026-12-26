-- Refutation: two parallel tiers are not a run of tiers with one phosphatase (Theorem 18 does not apply to them).
import EnzymeLoadingLean.Statement
open EL.Gen
theorem refute (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : ¬ (netPar n hn).SharedRun 1 (fun t => if t = 0 then 0 else 1) (.inl 0) (.inl 2) := by
  intro h
  have := h.next 0 one_pos ⟨0, hn 1⟩
  have h2 : (.inl 1 : (netPar n hn).Free) ∈ (netPar n hn).act 1 ⟨0, hn 1⟩ := Finset.mem_insert_self _ _
  erw [this] at h2; simp at h2
