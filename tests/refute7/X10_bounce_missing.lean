-- Refutation (Phase 07, C3): without the no-bounce hypothesis a connected word can rise twice
-- (1, 2, 1, 2, 3: rise, bounce 2 → 1, rise): `rise_unique` needs ¬ Bounce.
import EnzymeLoadingLean.Words
open EL.Words
def lv (c : Nat) : Nat := [1, 2, 1, 2, 3].getD c 0
theorem refute : ¬ ∀ ℓ : ℕ → ℕ, LevelSeq true 4 ℓ → Connected 4 ℓ → ∀ r r', Rise 4 ℓ r → Rise 4 ℓ r' → r = r' := by
  intro h
  have hs : LevelSeq true 4 lv := ⟨by omega, fun _ => by omega, rfl, rfl, by
    intro c hc; interval_cases c <;> decide⟩
  have hc : Connected 4 lv := ⟨fun ⟨c, h1, h2, h3⟩ => by interval_cases c <;> simp_all [lv],
    fun ⟨c, h1, h2, h3⟩ => by interval_cases c <;> simp_all [lv]⟩
  exact absurd (h lv hs hc 0 2 ⟨by omega, rfl, rfl⟩ ⟨by omega, rfl, rfl⟩) (by omega)
