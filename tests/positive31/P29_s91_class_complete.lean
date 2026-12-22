-- Positive (Phase 31): the class that rises at L - 2 in full (Propositions S91, S92): every word has value ≥ 0; the
-- dead bound links with the rule forms of Theorem 25.
import EnzymeLoadingLean.S92
open EL EL.Path EL.S91 EL.S92 EL.PrefixKP
example (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : EL.Deriv.Ent)
    (hF : F ∈ TierDB.firstL) (ws : List EL.Deriv.Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m)
    (r s e : Nat) (hr : r < 144) (hs : s < 28) (he : e < 33) :
    0 ≤ classVal2 n W F ws r s e :=
  S91_class_complete n hn m W hW F hF ws hws hlen r s e hr hs he
example (n : ℕ → ℝ) (τ m : ℕ) (hτ : τ ≤ m) :
    beta n (m + 3) τ = delta n (m + 3) τ + n (m + 2) * n (m + 3) +
      (n (m + 1) + 1) * (n (m + 2) + 1) * n (m + 3) * Am n τ m := beta_link n τ m hτ
example : EL.S92Data.extH.length = 32 := extH_len
