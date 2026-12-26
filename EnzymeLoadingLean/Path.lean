/-
  path products, weighted suffix sums and the threshold forms of Theorem 25 (main text), for paths of
  any length.  Sizes are real numbers `n u` (u = tier), all >= 1 where needed; nothing is truncated.

  Notation (half-open, so that no natural-number subtraction is needed):
    prI a b = ∏_{a ≤ u < b} (n_u + 1)          (the paper's pr(a, b - 1); empty product 1)
    WSI f a b = Σ_{a ≤ j < b} f j * prI (j+1) b  (weighted suffix sum)
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace EL.Path
open Finset

variable (n : ℕ → ℝ)

def prI (a b : ℕ) : ℝ := ∏ u ∈ Ico a b, (n u + 1)

def WSI (f : ℕ → ℝ) (a b : ℕ) : ℝ := ∑ j ∈ Ico a b, f j * prI n (j + 1) b

theorem prI_self (a : ℕ) : prI n a a = 1 := by simp [prI]

theorem prI_of_le (a b : ℕ) (h : b ≤ a) : prI n a b = 1 := by simp [prI, Ico_eq_empty_of_le h]

theorem prI_succ (a b : ℕ) (h : a ≤ b) : prI n a (b + 1) = prI n a b * (n b + 1) := by
  simp [prI, Finset.prod_Ico_succ_top h]

theorem prI_pos (hn : ∀ u, 0 ≤ n u) (a b : ℕ) : 0 < prI n a b :=
  Finset.prod_pos (fun u _ => by linarith [hn u])

/-- **Horner step**: extending the path by one tier. -/
theorem WSI_succ (f : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) :
    WSI n f a (b + 1) = (n b + 1) * WSI n f a b + f b := by
  unfold WSI
  rw [Finset.sum_Ico_succ_top h, prI_self, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j + 1 ≤ b := by simp at hj; omega
  rw [prI_succ n _ _ hj']; ring

theorem WSI_empty (f : ℕ → ℝ) (a : ℕ) : WSI n f a a = 0 := by simp [WSI]

theorem WSI_add (f g : ℕ → ℝ) (a b : ℕ) : WSI n (fun j => f j + g j) a b = WSI n f a b + WSI n g a b := by
  simp [WSI, add_mul, Finset.sum_add_distrib]

theorem WSI_smul (k : ℝ) (f : ℕ → ℝ) (a b : ℕ) : WSI n (fun j => k * f j) a b = k * WSI n f a b := by
  simp [WSI, Finset.mul_sum, mul_assoc]

theorem WSI_nonneg (hn : ∀ u, 0 ≤ n u) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (a b : ℕ) : 0 ≤ WSI n f a b :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (hf j) (le_of_lt (prI_pos n hn _ _)))

/-- **Telescoping**: ∏_{a ≤ u < b} (n_u + 1) = 1 + Σ_{a ≤ j < b} n_j ∏_{j < u < b} (n_u + 1). -/
theorem prI_telescope (a b : ℕ) (h : a ≤ b) : prI n a b = 1 + WSI n n a b := by
  induction b, h using Nat.le_induction with
  | base => simp [prI_self, WSI_empty]
  | succ b hab ih => rw [prI_succ n a b hab, WSI_succ n n a b hab, ih]; ring

theorem prI_ge_one (hn : ∀ u, 0 ≤ n u) (a b : ℕ) : 1 ≤ prI n a b := by
  rcases le_total a b with h | h
  · rw [prI_telescope n a b h]; linarith [WSI_nonneg n hn n hn a b]
  · rw [prI_of_le n a b h]

/-! ## The sequences d and c of Theorem 25 -/

/-- Π_i = pr(0, i - 1) -/
def Pi (i : ℕ) : ℝ := prI n 0 i

/-- d_0 = 0, d_{i+1} = (n_i + 1) d_i + (-1)^i -/
def d : ℕ → ℝ
  | 0 => 0
  | i + 1 => (n i + 1) * d i + (-1) ^ i

/-- c_i = Π_i - d_i -/
def c (i : ℕ) : ℝ := Pi n i - d n i

theorem c_succ (i : ℕ) : c n (i + 1) = (n i + 1) * c n i - (-1) ^ i := by
  simp only [c, Pi, d, prI_succ n 0 i (Nat.zero_le i)]; ring

/-- For sizes >= 1: c_i >= 1 for every i, and d_i >= 1 for every i >= 1 (d_0 = 0). -/
theorem cd_bounds (hn : ∀ u, 1 ≤ n u) (i : ℕ) : 1 ≤ c n i ∧ (i = 0 ∨ 1 ≤ d n i) := by
  induction i with
  | zero => simp [c, Pi, d, prI_self]
  | succ i ih =>
    obtain ⟨hc, hd⟩ := ih
    have hni := hn i
    refine ⟨?_, Or.inr ?_⟩
    · rw [c_succ]
      rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] <;> nlinarith
    · simp only [d]
      rcases hd with rfl | hd
      · simp [d]
      · rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] <;> nlinarith

theorem d_nonneg (hn : ∀ u, 1 ≤ n u) (i : ℕ) : 0 ≤ d n i := by
  rcases (cd_bounds n hn i).2 with rfl | h
  · simp [d]
  · linarith

/-! ## Generic threshold forms Q(W) = (W+1)^2 - β (W+2) + δ -/

def Q (β δ W : ℝ) : ℝ := (W + 1) ^ 2 - β * (W + 2) + δ

/-- the largest root in z = W + 1 of z^2 - β z + (δ - β) (the real part when there is no real root) -/
noncomputable def zstar (β δ : ℝ) : ℝ := (β + Real.sqrt (β ^ 2 + 4 * β - 4 * δ)) / 2

/-- the largest root W of Q -/
noncomputable def Wstar (β δ : ℝ) : ℝ := zstar β δ - 1

theorem Q_nonneg_of_ge (β δ W : ℝ) (h : Wstar β δ ≤ W) : 0 ≤ Q β δ W := by
  unfold Wstar zstar at h; unfold Q
  set D := β ^ 2 + 4 * β - 4 * δ
  have hs := Real.sqrt_nonneg D
  by_cases hD : 0 ≤ D
  · have hsq := Real.sq_sqrt hD
    -- Q = (z - z1)(z - z2), z1 = (β + s)/2, z2 = (β - s)/2, z = W + 1 >= z1 >= z2
    have : (W + 1) ^ 2 - β * (W + 2) + δ =
        (W + 1 - (β + Real.sqrt D) / 2) * (W + 1 - (β - Real.sqrt D) / 2) := by
      have : δ = (β ^ 2 + 4 * β - D) / 4 := by simp only [D]; ring
      rw [this]; nlinarith [hsq]
    rw [this]
    apply mul_nonneg <;> linarith
  · push Not at hD
    nlinarith [sq_nonneg (W + 1 - β / 2)]

/-- if δ ≤ β then the largest root satisfies z* ≥ β, hence W ≥ W* gives W + 1 ≥ β -/
theorem z_ge_beta_of_ge (β δ W : ℝ) (hδ : δ ≤ β) (h : Wstar β δ ≤ W) : β ≤ W + 1 := by
  unfold Wstar zstar at h
  have hD : 0 ≤ β ^ 2 + 4 * β - 4 * δ ∨ True := Or.inr trivial
  have : |β| ≤ Real.sqrt (β ^ 2 + 4 * β - 4 * δ) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have := le_abs_self β
  linarith

/-- W* of a nonempty family of forms: the largest of their largest roots -/
noncomputable def WstarL (f0 : ℝ × ℝ) (fs : List (ℝ × ℝ)) : ℝ :=
  fs.foldr (fun f m => max (Wstar f.1 f.2) m) (Wstar f0.1 f0.2)

theorem le_WstarL (f0 : ℝ × ℝ) (fs : List (ℝ × ℝ)) : ∀ f ∈ f0 :: fs, Wstar f.1 f.2 ≤ WstarL f0 fs := by
  induction fs with
  | nil => intro f hf; simp at hf; subst hf; simp [WstarL]
  | cons g gs ih =>
    intro f hf
    simp only [WstarL, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hf with rfl | hf
    · exact le_trans (ih _ (List.mem_cons_self ..)) (le_max_right _ _)
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact le_max_left _ _
      · exact le_trans (ih f (List.mem_cons_of_mem _ hf)) (le_max_right _ _)

theorem WstarL_le (f0 : ℝ × ℝ) (fs : List (ℝ × ℝ)) (X : ℝ) (h : ∀ f ∈ f0 :: fs, Wstar f.1 f.2 ≤ X) :
    WstarL f0 fs ≤ X := by
  induction fs with
  | nil => simpa [WstarL] using h f0 List.mem_cons_self
  | cons g gs ih =>
    simp only [WstarL, List.foldr_cons] at ih ⊢
    refine max_le (h g (List.mem_cons_of_mem _ List.mem_cons_self)) (ih (fun f hf => h f ?_))
    rcases List.mem_cons.1 hf with rfl | hf
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)

end EL.Path
