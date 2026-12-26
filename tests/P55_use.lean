-- Positive: the theorems used on concrete networks, both sides.
import EnzymeLoadingLean.Core
open EL.Network EL.Gen
abbrev B := netKP 4 (by norm_num) (fun _ => 2) (fun _ => by norm_num)
theorem positive_safe (k : B.Re → ℝ) (x : B.Sp → ℝ) (h : B.net.PosSteadyState k x) (hl : B.LoadLE x (1 / EL.Path.WstarT (fun _ => ((2 : ℕ) : ℝ)) 4)) :
    StableSign (B.net.jac k x) B.net.rank := (Theorem25 4 (by norm_num) (fun _ => 2) (fun _ => by norm_num)).2.1 k x h hl
theorem positive_unsafe (lam : ℝ) (h : 1 / EL.Path.WstarT (fun _ => ((2 : ℕ) : ℝ)) 4 < lam) :
    ∃ k x, B.net.PosSteadyState k x ∧ B.LoadLE x lam ∧ ∃ μ : ℝ, 0 < μ ∧ ∃ v : B.Sp → ℝ, v ≠ 0 ∧ (B.net.jac k x).mulVec v = μ • v :=
  (Theorem25 4 (by norm_num) (fun _ => 2) (fun _ => by norm_num)).2.2 lam h
-- three cycles with 1, 2, 2 sites and own phosphatases are safe at loading 1
example := cascade_own 3 (by norm_num) (fun t => if t = 0 then 1 else 2) (fun t => by split_ifs <;> norm_num) 1 one_pos
  (fun t _ => by split_ifs <;> norm_num)
example := exists_state B 1000 (by norm_num)
