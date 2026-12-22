-- Positive (Phase 32): Lemma S136 (c) and the K, P terms of Proposition S137.
import EnzymeLoadingLean.S137
open EL EL.Path EL.S91 EL.S92 EL.PrefixKP EL.S82 EL.Deriv
example (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : EL.Deriv.Ent)
    (hF : F ∈ TierDB.firstL) (ws : List EL.Deriv.Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 2)
    (k : Nat) (hk : k ∈ genL1) :
    0 ≤ Kt (pre n W F ws) (fun x => ev (EL.Cone.letterOf 2 k) (n (ws.length + 1)) W x 19) :=
  (S137_KP n hn m W hW F hF ws hws hlen k hk).1
example : genL1.length = 42 := by decide
