-- Positive (Phase 43): the safe side for a path of five tiers of size 2 (use of the final statement).
import EnzymeLoadingLean.SafeTransfer
open EL.S58 EL.Path
theorem positive (W : ℝ) (hW : WstarT (fun _ => ((2 : ℕ) : ℝ)) 5 ≤ W) (w : ℕ → ℕ) (hv : Valid true 5 w) :
    0 ≤ val true 5 (fun _ => 2) W w := EL.Safe.safe_transfer (fun _ => 2) (fun _ => by norm_num) W 5 (by norm_num) hW w hv
