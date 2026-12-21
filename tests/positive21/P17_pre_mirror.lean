-- Positive (Phase 21): the prefix rows are mirror symmetric: for every word there is a word of the same length
-- whose row is the row permuted by σ (e₁ ↔ e₂, K ↔ P).
import EnzymeLoadingLean.FFMirror
open EL EL.Deriv EL.PrefixKP EL.FF
example (n : ℕ → ℝ) (W : ℝ) (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) :
    ∃ F' ∈ TierDB.firstL, ∃ ws' : List Ent, (∀ M ∈ ws', M ∈ TierDB.midL) ∧ ws'.length = ws.length ∧
      ∀ y, pre n W F' ws' y = pre n W F ws (sg y) := by
  obtain ⟨F', hF', hm⟩ := first_partner F hF
  exact ⟨F', hF', pre_mirror n W F F' hm ws hws⟩
