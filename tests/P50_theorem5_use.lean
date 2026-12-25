-- Positive: the 3-site cycle has the safe loading 1/2; for a single-site cycle every loading is safe.
import EnzymeLoadingLean.NSiteNet
open EL.Network EL.Cascade EL.NSite
theorem positive_safe (k : Rx 3 → ℝ) (x : Sp 3 → ℝ) (h : (cycle 3).PosSteadyState k x) (hl : LoadingLE cascade 1 (fun _ => 3) x (1 / 2)) :
    StableSign ((cycle 3).jac k x) (cycle 3).rank :=
  (Theorem5 3 (by norm_num)).1 k x h (by norm_num; norm_num at hl; exact hl)
theorem positive_unsafe : ∃ (k : Rx 3 → ℝ) (x : Sp 3 → ℝ), (cycle 3).PosSteadyState k x ∧ LoadingLE cascade 1 (fun _ => 3) x (51 / 100) ∧
    ∃ μ : ℝ, 0 < μ ∧ ∃ v : Sp 3 → ℝ, v ≠ 0 ∧ ((cycle 3).jac k x).mulVec v = μ • v :=
  (Theorem5 3 (by norm_num)).2 (51 / 100) (by norm_num)
theorem positive_single (k : Rx 1 → ℝ) (x : Sp 1 → ℝ) (h : (cycle 1).PosSteadyState k x) : StableSign ((cycle 1).jac k x) (cycle 1).rank :=
  safe 1 le_rfl k x h (fun E _ => by norm_num)
