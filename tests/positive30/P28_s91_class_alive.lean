-- Positive (Phase 30): the class that rises at L - 2: the value of every word is ≥ 0 unless the tail is coupled and
-- the prefix is dead (f = 1, K and P parts dormant); 48 alive entries.
import EnzymeLoadingLean.S91Alive
open EL EL.Path EL.S91 EL.PrefixKP
example (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : EL.Deriv.Ent)
    (hF : F ∈ TierDB.firstL) (ws : List EL.Deriv.Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m)
    (r s e : Nat) (hr : r < 144) (hs : s < 28) (he : e < 33)
    (hnd : ¬ (coupled r s e ∧ pre n W F ws 1 ≠ 0 ∧ pre n W F ws 4 = 0 ∧ pre n W F ws 7 = 0)) :
    0 ≤ classVal2 n W F ws r s e :=
  S91_class_alive n hn m W hW F hF ws hws hlen r s e hr hs he hnd
example : EL.S91AliveData.aliveH.length = 48 := aliveH_len
