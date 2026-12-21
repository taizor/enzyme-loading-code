-- Positive (Phase 21): the 24 first-family tails are 12 certified tails and their 12 mirrors; (hFF) and S88 hold.
import EnzymeLoadingLean.FFAll
open EL EL.FF
example : ffMir.all (fun p => tailMir p.2 p.1) = true := ffMir_ok
example : ffData.length = 12 ∧ ffQ.length = 24 := by decide
example (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (m : ℕ) (W : ℝ)
    (hW : EL.Path.WstarT (fun t => (N t : ℝ)) (m + 4) ≤ W) := S88_full N hN m W hW
