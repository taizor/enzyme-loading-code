-- Positive (Phase 13): the obligation (hFF) of the S88 assembly holds on every actual path with W ≥ W*.
import EnzymeLoadingLean.FFAll
open EL EL.FF EL.TailCov EL.Tails EL.S82
example (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : EL.Path.WstarT n (m + 4) ≤ W) (F : EL.Deriv.Ent)
    (hF : F ∈ EL.TierDB.firstL) (ws : List EL.Deriv.Ent) (hws : ∀ M ∈ ws, M ∈ EL.TierDB.midL) (hlen : ws.length = m + 1) :
    ∀ r < 144, ∀ e < 33, pc r e ≠ 0 → gd EL.TailData.uOfC (pc r e - 1) 0 ≠ 0 →
      gd EL.TailPart.uModeC (gd EL.TailData.uOfC (pc r e - 1) 0 - 1) 9 = 4 →
      0 ≤ classVal n W F ws (riseL.getD r 0) (lastL.getD e 0) := hFF_proved n hn m W hW F hF ws hws hlen
