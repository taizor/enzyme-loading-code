/-
  **Theorems 18 and 21 of the paper**: the paths of two tiers in Theorems 20 and 22.
-/
import EnzymeLoadingLean.OneP
import EnzymeLoadingLean.TwoK

set_option Elab.async false

namespace EL.Gen
open Finset

/-- **Theorem 18 of the paper**: two tiers, one phosphatase on both -/
theorem Theorem18 (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : (net18 n hn).Exact (W18 (n 0) (n 1)) := by
  have h : (net18 n hn).Exact (W20 (fun u => (n u : ℝ)) 1) := Theorem20 1 le_rfl n hn
  have h0 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
  have h1 : (1 : ℝ) ≤ n 1 := by exact_mod_cast hn 1
  have e : W20 (fun u => (n u : ℝ)) 1 = W18 (n 0) (n 1) := by
    have p1 : pv (fun u => (n u : ℝ)) 1 = n 1 * (n 0 + 2) := by
      simp only [pv, qp, mul_zero]; exact max_eq_left (by positivity)
    have r : W20 (fun u => (n u : ℝ)) 1 = max ((range 2).sup' ⟨0, by simp⟩ (fun t => alt (fun u => (n u : ℝ)) (1 - t) t (pv (fun u => (n u : ℝ)) t - 1)))
        (root2 (alt (fun u => (n u : ℝ)) 1 0 (n 0 - 1)) (n 0 - 1) ((n 0 : ℝ) ^ 2 * pr (fun u => (n u : ℝ)) 1 0)) := rfl
    have a0 : alt (fun u => (n u : ℝ)) 1 0 ((n 0 : ℝ) - 1) = (n 1 + 1) * (n 0 - 1) := by simp only [alt]; norm_num
    have a1 : alt (fun u => (n u : ℝ)) (1 - 1) 1 (pv (fun u => (n u : ℝ)) 1 - 1) = n 1 * (n 0 + 2) - 1 := by rw [p1]; rfl
    have a2 : root2 (alt (fun u => (n u : ℝ)) 1 0 (n 0 - 1)) (n 0 - 1) ((n 0 : ℝ) ^ 2 * pr (fun u => (n u : ℝ)) 1 0) = root ((n 0 - 1) * (n 1 + 2)) ((2 * n 0 - 1) * (n 1 + 1)) := by
      rw [a0]; simp only [root2, root, pr, zero_add, mul_one]
      congr 2
      · ring
      · congr 1; ring
    rw [r, W18, ← a1, ← a2]
    apply le_antisymm
    · refine max_le (Finset.sup'_le _ _ fun t ht => ?_) (le_max_right _ _)
      have := mem_range.1 ht
      interval_cases t
      · exact le_max_of_le_right (root2_ge _ _ _ _ (mul_nonneg (by positivity) (pr_pos _ (fun u => by exact_mod_cast hn u) _ _).le) le_rfl).1
      · exact le_max_left _ _
    · exact max_le (le_max_of_le_left (Finset.le_sup' (fun t => alt (fun u => (n u : ℝ)) (1 - t) t (pv (fun u => (n u : ℝ)) t - 1)) (by simp : 1 ∈ range 2))) (le_max_right _ _)
  rw [e] at h; exact h

/-- W* of Theorem 21 -/
noncomputable def W21 (nA nB : ℝ) : ℝ := max (nB * (nA + 2) - 1) (nA * (nB + 2) - 1)

/-- **Theorem 21 of the paper**: two tiers, one kinase on both -/
theorem Theorem21 (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : (TwoK.net22 2 0 1 one_pos one_lt_two n hn).Exact (W21 (n 0) (n 1)) := by
  have h := TwoK.Theorem22 2 0 1 one_pos one_lt_two n hn
  have k0 : TwoK.K22 (fun t => (n t : ℝ)) 0 1 0 = n 0 * (n 1 + 2) - 1 := by
    rw [TwoK.K22, show (Icc 0 1).erase 0 = ({1} : Finset ℕ) by decide, prod_singleton]; norm_num; left; ring
  have k1 : TwoK.K22 (fun t => (n t : ℝ)) 0 1 1 = n 1 * (n 0 + 2) - 1 := by
    rw [TwoK.K22, show (Icc 0 1).erase 1 = ({0} : Finset ℕ) by decide, prod_singleton]; norm_num; left; ring
  have e : TwoK.W22 (fun t => (n t : ℝ)) 2 (by norm_num) 0 1 = W21 (n 0) (n 1) := by
    unfold TwoK.W22 W21
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun t ht => ?_
      have := mem_range.1 ht
      rw [ite_eq_left (by omega)]
      interval_cases t
      · rw [k0]; exact le_max_right _ _
      · rw [k1]; exact le_max_left _ _
    · rw [← k0, ← k1]
      exact max_le (Finset.le_sup' (fun i => if 0 ≤ i ∧ i ≤ 1 then TwoK.K22 (fun t => (n t : ℝ)) 0 1 i else (n i : ℝ) - 1) (by simp : 1 ∈ range 2))
        (Finset.le_sup' (fun i => if 0 ≤ i ∧ i ≤ 1 then TwoK.K22 (fun t => (n t : ℝ)) 0 1 i else (n i : ℝ) - 1) (by simp : 0 ∈ range 2))
  rw [e] at h; exact h
end EL.Gen
