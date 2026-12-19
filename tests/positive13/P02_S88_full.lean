-- Positive (Phase 13): S88 on integer paths without remaining hypotheses (type of S88_full).
import EnzymeLoadingLean.FFAll
open EL EL.FF EL.TailCov EL.Tails EL.S82
example (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (m : ℕ) (W : ℝ) (hW : EL.Path.WstarT (fun t => (N t : ℝ)) (m + 4) ≤ W)
    (F : EL.Deriv.Ent) (hF : F ∈ EL.TierDB.firstL) (ws : List EL.Deriv.Ent) (hws : ∀ M ∈ ws, M ∈ EL.TierDB.midL)
    (hlen : ws.length = m + 1) :
    ∀ r < 144, ∀ e < 33, 0 ≤ classVal (fun t => (N t : ℝ)) W F ws (riseL.getD r 0) (lastL.getD e 0) :=
  S88_full N hN m W hW F hF ws hws hlen
