/-
  Phase 09 (G), split off in Phase 19: the 44 certified U parts of the Phase 02 batch in the obligation (hU).
  * `C1U_of_44`: the 44 certified U classes satisfy their obligation (`EL.U44.C1U_44`).
  * `remaining_hU`: (hU) reduces to the U classes outside the first family and outside the 44 (used by the Phase 10-14
    chain; the proof of S88 uses `EL.UConeBase.hU_cone` instead).
-/
import EnzymeLoadingLean.S88Asm
import EnzymeLoadingLean.U44

namespace EL.S88Asm
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.PrefixKP EL.Tails EL.Cone EL.Path EL.Support EL.S82 EL.U44

/-- the 44 certified U classes satisfy their obligation -/
theorem C1U_of_44 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (k : Nat) (hk : k < 44) :
    C1U n W m ((hint44.getD k default).2 - 1) := fun y hy => C1U_44 n hn m W hW k hk y hy

/-- **S88-REMAINING-OBLIGATIONS** (U part): with the 44 proved, the obligation (hU) is equivalent to (C1) for the U
classes outside the first family and outside the 44 -/
theorem remaining_hU (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (h : ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → (∀ k < 44, (hint44.getD k default).2 - 1 ≠ u) → C1U n W m u) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u := by
  intro u hu hm
  by_cases h44 : ∃ k < 44, (hint44.getD k default).2 - 1 = u
  · obtain ⟨k, hk, rfl⟩ := h44; exact C1U_of_44 n hn m W hW k hk
  · push_neg at h44; exact h u hu hm h44

end EL.S88Asm
