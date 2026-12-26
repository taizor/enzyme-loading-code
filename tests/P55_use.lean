-- Positive: the theorems used on concrete networks, both sides.
import EnzymeLoadingLean.Core
open EL.Network EL.Gen
abbrev B := netKP 4 (by norm_num) (fun _ => 2) (fun _ => by norm_num)
theorem positive_safe (k : B.Re → ℝ) (x : B.Sp → ℝ) (h : B.net.PosSteadyState k x) (hl : B.LoadLE x (1 / EL.Path.WstarT (fun _ => ((2 : ℕ) : ℝ)) 4)) :
    StableSign (B.net.jac k x) B.net.rank := (Theorem25 4 (by norm_num) (fun _ => 2) (fun _ => by norm_num)).2.1 k x h hl
theorem positive_unsafe (lam : ℝ) (h : 1 / EL.Path.WstarT (fun _ => ((2 : ℕ) : ℝ)) 4 < lam) :
    ∃ k x, B.net.PosSteadyState k x ∧ B.LoadLE x lam ∧ ∃ μ : ℝ, 0 < μ ∧ ∃ v : B.Sp → ℝ, v ≠ 0 ∧ (B.net.jac k x).mulVec v = μ • v :=
  (Theorem25 4 (by norm_num) (fun _ => 2) (fun _ => by norm_num)).2.2 lam h
namespace EL.Gen
open Finset EL.Network
/-- a cascade of any length in which every tier has its own phosphatase (0: the kinase of tier 0, t + 1: the phosphatase of tier t):
safe at loading 1/W for W > 0, W ≥ n_t - 1 -/
theorem cascade_own (T : ℕ) (hT : 0 < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (hW : 0 < W) (h : ∀ t < T, (n t : ℝ) - 1 ≤ W) :
    (path (ε := Fin (T + 1)) T n (fun t => univ.filter (fun e => e.1 = t + 1 ∨ (t = 0 ∧ e.1 = 0))) hn ⟨0, mem_filter.2 ⟨mem_univ _, Or.inr ⟨rfl, rfl⟩⟩⟩
      (fun e => ⟨e.1 - 1, by omega, mem_filter.2 ⟨mem_univ _, by omega⟩⟩)).Safe (1 / W) := by
  refine Theorem7 W hW (fun t => h t.1 t.2) (path_forest _ _ _ _ _ _) (fun e t t' i i' h1 h2 => ?_)
  rcases (mem_act _ _ _).1 h1 with ⟨e1, a1, b1⟩ | ⟨_, b1⟩ <;> rcases (mem_act _ _ _).1 h2 with ⟨e2, a2, b2⟩ | ⟨_, b2⟩
  · injection b1 with b1; injection b2 with b2; subst b1; subst b2
    have a1 := (mem_filter.1 a1).2; have a2 := (mem_filter.1 a2).2; exact Fin.ext (by omega)
  · cases b2
  · cases b1
  · cases b1
end EL.Gen
-- three cycles with 1, 2, 2 sites and own phosphatases are safe at loading 1
example := cascade_own 3 (by norm_num) (fun t => if t = 0 then 1 else 2) (fun t => by split_ifs <;> norm_num) 1 one_pos
  (fun t _ => by split_ifs <;> norm_num)
example := exists_state B 1000 (by norm_num)
