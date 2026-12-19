-- Positive (Phase 13): the dead-word classification and chain bound (types of pre_class and dead_le).
import EnzymeLoadingLean.FFDead
open EL EL.FF EL.Chain
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (y : EL.Support.Row) (hy : y ∈ Hd n t) (u : EL.Support.Row)
    (hu : Opp u) : EL.Support.ip u y ≤ Bd n t u := dead_le n hn t y hy u hu
example (n : ℕ → ℝ) (W : ℝ) (F : EL.Deriv.Ent) (hF : F ∈ EL.TierDB.firstL) (ws : List EL.Deriv.Ent)
    (hws : ∀ M ∈ ws, M ∈ EL.TierDB.midL) (h1 : EL.PrefixKP.pre n W F ws 1 = 1) :
    (EL.PrefixKP.pre n W F ws 2, EL.PrefixKP.pre n W F ws 3) ∈ EL.S64.Ht n ws.length :=
  (pre_class n W F hF ws hws h1).1
