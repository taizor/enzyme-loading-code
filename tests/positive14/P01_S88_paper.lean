-- Positive (Phase 14): Theorem S88 of the supplement for stored letters, T ≥ 4, without hypotheses.
import EnzymeLoadingLean.S88Paper
open EL EL.S88Paper EL.TailCov EL.S82
example (T : ℕ) (hT : 4 ≤ T) (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (W : ℝ)
    (hW : EL.Path.WstarT (fun t => (N t : ℝ)) T ≤ W) (F : EL.Deriv.Ent) (hF : F ∈ EL.TierDB.firstL)
    (ws : List EL.Deriv.Ent) (hws : ∀ M ∈ ws, M ∈ EL.TierDB.midL) (hlen : ws.length = T - 3) :
    ∀ r < 144, ∀ e < 33, 0 ≤ classVal (fun t => (N t : ℝ)) W F ws (riseL.getD r 0) (lastL.getD e 0) :=
  S88 T hT N hN W hW F hF ws hws hlen
