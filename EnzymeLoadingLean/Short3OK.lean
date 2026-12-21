/-
  Phase 24: the kernel checks of the open three-tier triples with extreme start rows, and Proposition S150 for
  open-start paths of three tiers.
-/
import EnzymeLoadingLean.Short3O

set_option Elab.async false

namespace EL.Short
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen EL.S58 EL.Kron EL.Path

theorem rowExt_lens : (rowExt 1).length = 18 ∧ (rowExt 2).length = 42 := by constructor <;> decide

set_option maxRecDepth 100000 in
theorem o11_0 : (((rowExt 1).drop 0).take 4).all (fun g0 => rowO g0 1 1) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o11_1 : (((rowExt 1).drop 4).take 4).all (fun g0 => rowO g0 1 1) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o11_2 : (((rowExt 1).drop 8).take 4).all (fun g0 => rowO g0 1 1) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o11_3 : (((rowExt 1).drop 12).take 4).all (fun g0 => rowO g0 1 1) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o11_4 : (((rowExt 1).drop 16).take 4).all (fun g0 => rowO g0 1 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem o12_0 : (((rowExt 1).drop 0).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_1 : (((rowExt 1).drop 1).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_2 : (((rowExt 1).drop 2).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_3 : (((rowExt 1).drop 3).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_4 : (((rowExt 1).drop 4).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_5 : (((rowExt 1).drop 5).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_6 : (((rowExt 1).drop 6).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_7 : (((rowExt 1).drop 7).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_8 : (((rowExt 1).drop 8).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_9 : (((rowExt 1).drop 9).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_10 : (((rowExt 1).drop 10).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_11 : (((rowExt 1).drop 11).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_12 : (((rowExt 1).drop 12).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_13 : (((rowExt 1).drop 13).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_14 : (((rowExt 1).drop 14).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_15 : (((rowExt 1).drop 15).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_16 : (((rowExt 1).drop 16).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o12_17 : (((rowExt 1).drop 17).take 1).all (fun g0 => rowO g0 1 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem o22_0 : (((rowExt 2).drop 0).take 6).all (fun g0 => rowO g0 2 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o22_1 : (((rowExt 2).drop 6).take 6).all (fun g0 => rowO g0 2 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o22_2 : (((rowExt 2).drop 12).take 6).all (fun g0 => rowO g0 2 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o22_3 : (((rowExt 2).drop 18).take 6).all (fun g0 => rowO g0 2 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o22_4 : (((rowExt 2).drop 24).take 6).all (fun g0 => rowO g0 2 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o22_5 : (((rowExt 2).drop 30).take 6).all (fun g0 => rowO g0 2 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem o22_6 : (((rowExt 2).drop 36).take 6).all (fun g0 => rowO g0 2 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem o21_0 : (((rowExt 2).drop 0).take 42).all (fun g0 => rowO g0 2 1) = true := by
  decide +kernel

theorem o11_all : (rowExt 1).all (fun g0 => rowO g0 1 1) = true := by
  have hlen : (rowExt 1).length ≤ 4 * 5 := by have := rowExt_lens; omega
  have := all_of_chunks (fun g0 => rowO g0 1 1) (rowExt 1) 4 5 (fun j hj => by
    interval_cases j
    exacts [o11_0, o11_1, o11_2, o11_3, o11_4])
  rwa [List.take_of_length_le hlen] at this

theorem o12_all : (rowExt 1).all (fun g0 => rowO g0 1 2) = true := by
  have hlen : (rowExt 1).length ≤ 1 * 18 := by have := rowExt_lens; omega
  have := all_of_chunks (fun g0 => rowO g0 1 2) (rowExt 1) 1 18 (fun j hj => by
    interval_cases j
    exacts [o12_0, o12_1, o12_2, o12_3, o12_4, o12_5, o12_6, o12_7, o12_8, o12_9, o12_10, o12_11, o12_12, o12_13, o12_14, o12_15, o12_16, o12_17])
  rwa [List.take_of_length_le hlen] at this

theorem o22_all : (rowExt 2).all (fun g0 => rowO g0 2 2) = true := by
  have hlen : (rowExt 2).length ≤ 6 * 7 := by have := rowExt_lens; omega
  have := all_of_chunks (fun g0 => rowO g0 2 2) (rowExt 2) 6 7 (fun j hj => by
    interval_cases j
    exacts [o22_0, o22_1, o22_2, o22_3, o22_4, o22_5, o22_6])
  rwa [List.take_of_length_le hlen] at this

theorem o21_all : (rowExt 2).all (fun g0 => rowO g0 2 1) = true := by
  have hlen : (rowExt 2).length ≤ 42 * 1 := by have := rowExt_lens; omega
  have := all_of_chunks (fun g0 => rowO g0 2 1) (rowExt 2) 42 1 (fun j hj => by
    interval_cases j
    exacts [o21_0])
  rwa [List.take_of_length_le hlen] at this

/-- the open bound is above 2 n_t − 1 on the three tiers -/
theorem BO_ge (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) :
    2 * n 0 - 1 ≤ (n 0 + 1) * ((n 1 + 1) * (n 2 + 2)) + n 0 * (n 1 + 1) + n 1 * (n 2 + 1) - 1 ∧
    2 * n 1 - 1 ≤ (n 0 + 1) * ((n 1 + 1) * (n 2 + 2)) + n 0 * (n 1 + 1) + n 1 * (n 2 + 1) - 1 ∧
    2 * n 2 - 1 ≤ (n 0 + 1) * ((n 1 + 1) * (n 2 + 2)) + n 0 * (n 1 + 1) + n 1 * (n 2 + 1) - 1 := by
  have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
  have e1 : 2 * ((n 1 + 1) * (n 2 + 2)) ≤ (n 0 + 1) * ((n 1 + 1) * (n 2 + 2)) := by
    have : 0 ≤ (n 0 - 1) * ((n 1 + 1) * (n 2 + 2)) := by
      have : 0 ≤ n 0 - 1 := by linarith
      positivity
    nlinarith
  have e2 : 3 * (n 1 + 1) ≤ (n 1 + 1) * (n 2 + 2) := by nlinarith
  have e3 : 2 * (n 2 + 2) ≤ (n 1 + 1) * (n 2 + 2) := by nlinarith
  have e4 : 0 ≤ n 0 * (n 1 + 1) := by positivity
  have e5 : 0 ≤ n 1 * (n 2 + 1) := by positivity
  have e6 : 6 * (n 0 + 1) ≤ (n 0 + 1) * ((n 1 + 1) * (n 2 + 2)) := by nlinarith
  refine ⟨by linarith, by linarith, by linarith⟩

/-- the words with an extreme start row are ≥ 0 -/
theorem extO (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ)
    (hW : (n 0 + 1) * ((n 1 + 1) * (n 2 + 2)) + n 0 * (n 1 + 1) + n 1 * (n 2 + 1) - 1 ≤ W) (l1 l2 : Nat)
    (hl1 : l1 = 1 ∨ l1 = 2) (hl2 : l2 = 1 ∨ l2 = 2) (g0 : Nat) (hg0 : g0 ∈ rowExt l1) (g1 g2 : Nat)
    (hg1 : g1 ∈ gensOf 1) (hg2 : g2 ∈ gensOf 2) :
    0 ≤ (mat (letterOf 1 g0) (n 0) W * Pr l1 * mat (letterOf 1 g1) (n 1) W * Pr l2 * mat (letterOf 2 g2) (n 2) W)
      0 19 := by
  have hg0' : g0 ∈ gensOf 1 := by
    have h := rowExt_gens
    rcases hl1 with rfl | rfl
    · simpa using List.all_eq_true.1 h.1 g0 hg0
    · simpa using List.all_eq_true.1 h.2 g0 hg0
  by_cases hs : shOf (letterOf 1 g1) = (l2 : ℤ) - l1 ∧ shOf (letterOf 2 g2) = 3 - (l2 : ℤ)
  · have m1 : g1 ∈ shiftG 1 ((l2 : Int) - l1) := List.mem_filter.2 ⟨hg1, by simp [hs.1]⟩
    have m2 : g2 ∈ shiftG 2 (3 - (l2 : Int)) := List.mem_filter.2 ⟨hg2, by simp [hs.2]⟩
    have hrow : rowO g0 l1 l2 = true := by
      rcases hl1 with rfl | rfl <;> rcases hl2 with rfl | rfl
      · exact List.all_eq_true.1 o11_all g0 hg0
      · exact List.all_eq_true.1 o12_all g0 hg0
      · exact List.all_eq_true.1 o21_all g0 hg0
      · exact List.all_eq_true.1 o22_all g0 hg0
    exact ok3O_sound g0 g1 g2 l1 l2 hg0' hg1 hg2 (rowO_sound g0 l1 l2 hrow g1 m1 g2 m2) n hn W hW
  · rw [gen3_zero 1 (by norm_num) g0 g1 g2 l1 l2 0 hg0' hg1 hg2 _ _ _ W (by
      right; by_contra h; push Not at h; exact hs ⟨h.1, h.2⟩)]

theorem gen3O (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ)
    (hW : (n 0 + 1) * ((n 1 + 1) * (n 2 + 2)) + n 0 * (n 1 + 1) + n 1 * (n 2 + 1) - 1 ≤ W) (g0 g1 g2 l1 l2 : Nat)
    (hg0 : g0 ∈ gensOf 1) (hg1 : g1 ∈ gensOf 1) (hg2 : g2 ∈ gensOf 2) (hl1 : l1 = 1 ∨ l1 = 2) (hl2 : l2 = 1 ∨ l2 = 2) :
    0 ≤ (mat (letterOf 1 g0) (n 0) W * Pr l1 * mat (letterOf 1 g1) (n 1) W * Pr l2 * mat (letterOf 2 g2) (n 2) W)
      0 19 := by
  have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
  have hW0 : 2 * n 0 - 1 ≤ W := le_trans (BO_ge n hn).1 hW
  by_cases hs : shOf (letterOf 1 g0) = (l1 : ℤ)
  · have m0 : g0 ∈ shiftG 1 (l1 : Int) := List.mem_filter.2 ⟨hg0, by simp [hs]⟩
    have hcov : rowCover l1 = true := by rcases hl1 with rfl | rfl; exacts [rowCover_ok.1, rowCover_ok.2]
    have h := List.all_eq_true.1 hcov g0 m0
    rcases Bool.or_eq_true_iff.1 h with he | hc
    · exact extO n hn W hW l1 l2 hl1 hl2 g0 (by simpa using he) g1 g2 hg1 hg2
    · obtain ⟨c, _, hc⟩ := List.any_eq_true.1 hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hcl, hcg⟩, hok⟩ := hc
      have hassoc : ∀ g : Nat, mat (letterOf 1 g) (n 0) W * Pr l1 * mat (letterOf 1 g1) (n 1) W * Pr l2 *
          mat (letterOf 2 g2) (n 2) W = mat (letterOf 1 g) (n 0) W * (Pr l1 * mat (letterOf 1 g1) (n 1) W * Pr l2 *
          mat (letterOf 2 g2) (n 2) W) := fun g => by simp only [Matrix.mul_assoc]
      rw [hassoc, ← hcg]
      refine row_comb_nonneg c hok (n 0) W h0 hW0 _ (fun g hg => ?_)
      rw [← hassoc]
      have hsup := (Bool.and_eq_true _ _ ▸ hok).1
      have hgx : g ∈ rowExt l1 := by
        have := List.all_eq_true.1 hsup g hg; rw [hcl] at this; simpa using this
      exact extO n hn W hW l1 l2 hl1 hl2 g hgx g1 g2 hg1 hg2
  · have hlev : levN (0 : Fin 20).val = 0 := by decide
    rw [gen3_zero 1 (by norm_num) g0 g1 g2 l1 l2 0 hg0 hg1 hg2 _ _ _ W (by left; rw [hlev]; push_cast; simpa using hs)]

/-- **Proposition S150, open-start paths of three tiers** (with the bound of the path extended in front) -/
theorem open3 (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ)
    (hW : ((N 0 : ℝ) + 1) * ((N 1 + 1) * (N 2 + 2)) + N 0 * (N 1 + 1) + N 1 * (N 2 + 1) - 1 ≤ W) (w : ℕ → ℕ)
    (hv : Valid false 3 w) (hc : Connected false 3 w) : 0 ≤ val false 3 N W w := by
  have hn : ∀ u, (1 : ℝ) ≤ N u := fun u => by exact_mod_cast hN u
  have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
  have hb := BO_ge (fun u => (N u : ℝ)) hn
  exact piece3 false N hN W (le_trans hb.1 hW) (le_trans hb.2.1 hW) (le_trans hb.2.2 hW)
    (fun g0 hg0 g1 hg1 g2 hg2 l1 l2 hl1 hl2 => gen3O (fun u => (N u : ℝ)) hn W hW g0 g1 g2 l1 l2 hg0 hg1 hg2 hl1 hl2)
    w hv hc

end EL.Short
