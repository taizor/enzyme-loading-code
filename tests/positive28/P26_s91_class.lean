-- Positive (Phase 28): Proposition S91 for the class that rises at L - 2: the value of every word is ≥ 0 unless the
-- tail is one of the 48 coupled tails (the exceptional tails are checked in S91UExc0, S91UExc1).
import EnzymeLoadingLean.S91UExc
open EL EL.Path EL.S91
example (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : EL.Deriv.Ent)
    (hF : F ∈ TierDB.firstL) (ws : List EL.Deriv.Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m)
    (r s e : Nat) (hr : r < 144) (hs : s < 28) (he : e < 33) (hnc : ¬ coupled r s e) :
    0 ≤ classVal2 n W F ws r s e :=
  S91_class_all n hn m W hW F hF ws hws hlen r s e hr hs he hnc
example : ((List.range 144).map (fun r => ((EL.S91UData.excH.getD r []).filter (fun q => q.2 == 0)).length)).sum = 48 :=
  coupled_count
