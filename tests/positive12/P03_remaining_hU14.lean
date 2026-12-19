-- Positive (Phase 12): the obligation (hU) of the S88 assembly holds for every U class outside the first family, on
-- every integer path with W ≥ W* (types of remaining_hU14 and the chain lemmas).
import EnzymeLoadingLean.VxAll
open EL EL.Vx EL.S88Asm EL.Chain EL.TailCov
example (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (m : ℕ) (W : ℝ) (hW : EL.Path.WstarT (fun t => (N t : ℝ)) (m + 4) ≤ W) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U (fun t => (N t : ℝ)) W m u := remaining_hU14 N hN m W hW
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (u : EL.Support.Row) (h : Opp u) :
    EL.S64.hT n t u ≤ Bch n t u := chain_le n hn t u h
