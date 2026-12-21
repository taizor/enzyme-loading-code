/-
  Phase 23 (Phase 25: the coefficient tests moved to Short2K): two-tier pieces.

  A connected two-tier word has one level ℓ ∈ {1, 2} at the cut; its value is the (start, final) entry of F · P_ℓ · E
  (P_ℓ the projection on the states of level ℓ); F and E are nonnegative combinations of generators
  (`letter_inCone`), so the entry is ≥ 0 if it is ≥ 0 on every generator pair (`piece2`).  A closed two-tier piece sits
  at tiers 0, 1 of a path with T ≥ 3 tiers, so W ≥ W*(n_0, n_1, n_2) ≥ 3 n_0 (n_1 + 1) + 2 n_1 − 1 (`B2C_le`).
-/
import EnzymeLoadingLean.ShortBase
import EnzymeLoadingLean.Cones686.Cover

namespace EL.Short
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen EL.S58 EL.Path

/-! ## projections on a level -/

noncomputable def Pr (l : ℕ) : Matrix (Fin 20) (Fin 20) ℝ := Matrix.diagonal (fun k : Fin 20 => if levN k.val = l then (1 : ℝ) else 0)

theorem proj_entry (A B : Matrix (Fin 20) (Fin 20) ℝ) (l : ℕ) (s t : Fin 20) :
    (A * Pr l * B) s t = ∑ k : Fin 20, if levN k.val = l then A s k * B k t else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Pr, Matrix.diagonal_mul]
  split_ifs <;> simp

def onePlus (i : Nat) : Poly := [(1, []), (1, varMono i)]

/-! ## a two-tier piece -/

theorem countOf_eq (t : Nat) (ht : t < 3) : cntOf t = countOf t := by
  rw [← cntOf_len t ht]; exact (coverage t ht).1

/-- the value of a two-tier word through one level at the cut -/
theorem val2_proj (closed : Bool) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (hv : Valid closed 2 w) (l : ℕ)
    (hl : lvl closed 2 w 1 = l) :
    val closed 2 N W w = (tierMat closed 2 N W w 0 * Pr l * tierMat closed 2 N W w 1) (startSt closed) 19 := by
  rw [proj_entry]
  unfold val
  simp only [prodFrom, one_mul, zero_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs with hk
  · rfl
  · have := prefix_support closed 2 N W w hv 1 (by norm_num) k (by rw [hl]; exact_mod_cast hk)
    simp only [prodFrom, one_mul, zero_add] at this
    rw [this, zero_mul]

theorem val2_zero (closed : Bool) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (hv : Valid closed 2 w)
    (hl : ∀ k : Fin 20, (levN k.val : ℤ) ≠ lvl closed 2 w 1) : val closed 2 N W w = 0 := by
  unfold val
  simp only [prodFrom, one_mul, zero_add, Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  have := prefix_support closed 2 N W w hv 1 (by norm_num) k (hl k)
  simp only [prodFrom, one_mul, zero_add] at this
  rw [this, zero_mul]

/-- **a connected two-tier word** is ≥ 0 when every generator pair through levels 1, 2 passes the coefficient test -/
theorem piece2 (closed : Bool) (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ)
    (hW0 : 2 * (N 0 : ℝ) - 1 ≤ W) (hW1 : 2 * (N 1 : ℝ) - 1 ≤ W)
    (hgen : ∀ g0 ∈ gensOf (tierType closed 2 0), ∀ g1 ∈ gensOf 2, ∀ l : ℕ, (l = 1 ∨ l = 2) →
      0 ≤ (mat (letterOf (tierType closed 2 0) g0) (N 0) W * Pr l * mat (letterOf 2 g1) (N 1) W) (startSt closed) 19)
    (w : ℕ → ℕ) (hv : Valid closed 2 w) (hc : Connected closed 2 w) : 0 ≤ val closed 2 N W w := by
  have h0 : (1 : ℝ) ≤ N 0 := by exact_mod_cast hN 0
  have h1 : (1 : ℝ) ≤ N 1 := by exact_mod_cast hN 1
  have ht0 : tierType closed 2 0 < 3 := tierType_lt closed 2 0
  have ht1 : tierType closed 2 1 = 2 := by simp [tierType]
  obtain ⟨hc0, hc3⟩ := hc 1 le_rfl (by norm_num)
  by_cases hl : ∃ l : ℕ, (l = 1 ∨ l = 2) ∧ lvl closed 2 w 1 = l
  · obtain ⟨l, hl12, hl⟩ := hl
    rw [val2_proj closed N W w hv l hl]
    have hF := letter_inCone _ ht0 (w 0) (by rw [← countOf_eq _ ht0]; exact hv.2.2 0 (by norm_num)) (N 0) W h0 hW0
    have hE := letter_inCone 2 (by norm_num) (w 1)
      (by rw [← countOf_eq 2 (by norm_num), ← ht1]; exact hv.2.2 1 (by norm_num)) (N 1) W h1 hW1
    have hcone := inCone_mul _ _ _ _ (inCone_mul _ _ _ _ hF (inCone_of_mem {Pr l} (Pr l) rfl)) hE
    have e0 : tierMat closed 2 N W w 0 = mat (letterOf (tierType closed 2 0) (w 0)) (N 0) W := rfl
    have e1 : tierMat closed 2 N W w 1 = mat (letterOf 2 (w 1)) (N 1) W := by
      simp only [tierMat, letAt, ht1]
    rw [e0, e1]
    refine entry_nonneg_of_inCone _ _ hcone _ _ ?_
    rintro G ⟨A, ⟨F, ⟨g0, hg0, rfl⟩, P, hP, rfl⟩, E, ⟨g1, hg1, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff.1 hP]
    exact hgen g0 hg0 g1 hg1 l hl12
  · push Not at hl
    rw [val2_zero closed N W w hv (fun k hk => ?_)]
    have := levN_le k.val
    rcases (show levN k.val = 0 ∨ levN k.val = 1 ∨ levN k.val = 2 ∨ levN k.val = 3 by omega) with h | h | h | h <;>
      rw [h] at hk
    · exact hc0 (by rw [← hk]; rfl)
    · exact hl 1 (Or.inl rfl) hk.symm
    · exact hl 2 (Or.inr rfl) hk.symm
    · exact hc3 (by rw [← hk]; rfl)

/-! ## closed paths of two tiers -/

/-- B = 7 + 6 a_0 + 5 a_1 + 3 a_0 a_1 = 3 n_0 (n_1 + 1) + 2 n_1 − 1 -/
def B2C : Poly := [(7, []), (6, [1]), (5, [0, 1]), (3, [1, 1])]

/-- the first rule form of a three-tier path -/
theorem beta3_0 (n : ℕ → ℝ) : beta n 2 0 = n 0 * ((n 1 + 1) * (n 2 + 2)) + n 1 * (n 2 + 1) := by
  simp [beta, c, d, M, P, Pi, prI, Finset.prod_Ico_succ_top]

/-- W* of a three-tier path is at least β_0 − 1 -/
theorem beta3_le (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (W : ℝ) (hW : WstarT n 3 ≤ W) : beta n 2 0 ≤ W + 1 := by
  have hW' : WstarOdd n 2 ≤ W := by
    unfold WstarT at hW; rw [if_pos (by decide)] at hW; simpa using hW
  have hle := le_WstarL (betaLast n 2, deltaLast n 2) ((Finset.range 2).toList.map (fun i => (beta n 2 i, delta n 2 i)))
  have h := hle (beta n 2 0, delta n 2 0) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨0, by simp, rfl⟩))
  exact z_ge_beta_of_ge _ _ W (delta_le_beta n 2 hn 0 (by norm_num)) (le_trans h hW')

/-- the bound of a closed two-tier piece from the threshold of the first three tiers -/
theorem B2C_le (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (W : ℝ) (hW : WstarT n 3 ≤ W) :
    3 * n 0 * (n 1 + 1) + 2 * n 1 - 1 ≤ W := by
  have hb := beta3_le n hn W hW
  rw [beta3_0] at hb
  have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
  have : 0 ≤ n 0 * (n 1 + 1) * (n 2 - 1) := by
    have : 0 ≤ n 2 - 1 := by linarith
    positivity
  nlinarith

end EL.Short
