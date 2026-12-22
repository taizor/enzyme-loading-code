-- Positive (Phase 27): Proposition S91, (C2) and (C3): the K and P terms of every word of the class that rises at
-- L - 2 are ≥ 0, from the target for the route to Theorem S151.
import EnzymeLoadingLean.Core
open EL EL.Path EL.S91 EL.S82 EL.PrefixKP
example (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : EL.Deriv.Ent)
    (hF : F ∈ TierDB.firstL) (ws : List EL.Deriv.Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m)
    (r s e : Nat) (hr : r < 144) (hs : s < 28) (he : e < 33) :
    0 ≤ Kt (pre n W F ws) (fun x => tailR r s e x (n (ws.length + 1)) (n (ws.length + 2)) (n (ws.length + 3)) W) :=
  (S91_KP n hn m W hW F hF ws hws hlen r s e hr hs he).1
example (n : ℕ → ℝ) (W : ℝ) (F : EL.Deriv.Ent) (ws : List EL.Deriv.Ent) (r s e : Nat) :=
  classVal2_split n W F ws r s e
