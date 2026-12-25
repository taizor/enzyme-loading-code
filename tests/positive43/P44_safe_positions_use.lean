-- Positive (Phase 43): the safe side at actual positions, five tiers of size 2; no stored letter in the statement.
import EnzymeLoadingLean.SafePositions
open EL.S58 EL.Path EL.Words EL.GenRed
theorem positive (W : ℝ) (hW : WstarT (fun _ => ((2 : ℕ) : ℝ)) 5 ≤ W) (q : ℕ → EL.TierLink.LetterAt)
    (hq : ∀ c < 5, LetterOK W (tierType true 5 c) 2 (q c)) : 0 ≤ prodFrom (fun c => (q c).realMat W) 0 5 1 19 :=
  EL.Safe.safe_positions (fun _ => 2) (fun _ => by norm_num) W 5 (by norm_num) hW q hq
