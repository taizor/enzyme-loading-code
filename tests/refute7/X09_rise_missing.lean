-- Refutation (Phase 07, C3): connected closed words can rise (1, 2, 2, 2, 3 rises at tier 0): the class "no rise" is
-- not all words.
import EnzymeLoadingLean.Words
open EL.Words
def lv (c : Nat) : Nat := [1, 2, 2, 2, 3].getD c 0
theorem refute : ¬ ∀ ℓ : ℕ → ℕ, LevelSeq true 4 ℓ → Connected 4 ℓ → ∀ r, ¬ Rise 4 ℓ r := by
  intro h
  have hs : LevelSeq true 4 lv := ⟨by omega, fun _ => by omega, rfl, rfl, by
    intro c hc; interval_cases c <;> decide⟩
  have hc : Connected 4 lv := ⟨fun ⟨c, h1, h2, h3⟩ => by interval_cases c <;> simp_all [lv],
    fun ⟨c, h1, h2, h3⟩ => by interval_cases c <;> simp_all [lv]⟩
  exact h lv hs hc 0 ⟨by omega, rfl, rfl⟩
