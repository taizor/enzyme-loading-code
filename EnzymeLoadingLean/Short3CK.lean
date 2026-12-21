/-
  Phase 24: the kernel checks of the closed three-tier triples (four level blocks, chunks of first letters), and
  Proposition S150 for closed paths of three tiers.
-/
import EnzymeLoadingLean.Short3C

set_option Elab.async false

namespace EL.Short
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen EL.S58 EL.Kron EL.Path

theorem shift_lens : (shiftG 0 0).length = 8 ∧ (shiftG 0 1).length = 23 := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
theorem c11_0 : (((shiftG 0 0).drop 0).take 4).all (fun g0 => rowC g0 1 1) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem c11_1 : (((shiftG 0 0).drop 4).take 4).all (fun g0 => rowC g0 1 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c12_0 : (((shiftG 0 0).drop 0).take 1).all (fun g0 => rowC g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem c12_1 : (((shiftG 0 0).drop 1).take 1).all (fun g0 => rowC g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem c12_2 : (((shiftG 0 0).drop 2).take 1).all (fun g0 => rowC g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem c12_3 : (((shiftG 0 0).drop 3).take 1).all (fun g0 => rowC g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem c12_4 : (((shiftG 0 0).drop 4).take 1).all (fun g0 => rowC g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem c12_5 : (((shiftG 0 0).drop 5).take 1).all (fun g0 => rowC g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem c12_6 : (((shiftG 0 0).drop 6).take 1).all (fun g0 => rowC g0 1 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem c12_7 : (((shiftG 0 0).drop 7).take 1).all (fun g0 => rowC g0 1 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c22_0 : (((shiftG 0 1).drop 0).take 6).all (fun g0 => rowC g0 2 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem c22_1 : (((shiftG 0 1).drop 6).take 6).all (fun g0 => rowC g0 2 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem c22_2 : (((shiftG 0 1).drop 12).take 6).all (fun g0 => rowC g0 2 2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem c22_3 : (((shiftG 0 1).drop 18).take 6).all (fun g0 => rowC g0 2 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c21_0 : (((shiftG 0 1).drop 0).take 23).all (fun g0 => rowC g0 2 1) = true := by
  decide +kernel

theorem c11_all : (shiftG 0 0).all (fun g0 => rowC g0 1 1) = true := by
  have hlen : (shiftG 0 0).length ≤ 4 * 2 := by have := shift_lens; omega
  have := all_of_chunks (fun g0 => rowC g0 1 1) (shiftG 0 0) 4 2 (fun j hj => by
    interval_cases j
    exacts [c11_0, c11_1])
  rwa [List.take_of_length_le hlen] at this

theorem c12_all : (shiftG 0 0).all (fun g0 => rowC g0 1 2) = true := by
  have hlen : (shiftG 0 0).length ≤ 1 * 8 := by have := shift_lens; omega
  have := all_of_chunks (fun g0 => rowC g0 1 2) (shiftG 0 0) 1 8 (fun j hj => by
    interval_cases j
    exacts [c12_0, c12_1, c12_2, c12_3, c12_4, c12_5, c12_6, c12_7])
  rwa [List.take_of_length_le hlen] at this

theorem c22_all : (shiftG 0 1).all (fun g0 => rowC g0 2 2) = true := by
  have hlen : (shiftG 0 1).length ≤ 6 * 4 := by have := shift_lens; omega
  have := all_of_chunks (fun g0 => rowC g0 2 2) (shiftG 0 1) 6 4 (fun j hj => by
    interval_cases j
    exacts [c22_0, c22_1, c22_2, c22_3])
  rwa [List.take_of_length_le hlen] at this

theorem c21_all : (shiftG 0 1).all (fun g0 => rowC g0 2 1) = true := by
  have hlen : (shiftG 0 1).length ≤ 23 * 1 := by have := shift_lens; omega
  have := all_of_chunks (fun g0 => rowC g0 2 1) (shiftG 0 1) 23 1 (fun j hj => by
    interval_cases j
    exacts [c21_0])
  rwa [List.take_of_length_le hlen] at this

/-- every closed generator triple through levels 1, 2 is ≥ 0 above the threshold -/
theorem gen3C (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (hW : WstarT n 3 ≤ W) (g0 g1 g2 l1 l2 : Nat)
    (hg0 : g0 ∈ gensOf 0) (hg1 : g1 ∈ gensOf 1) (hg2 : g2 ∈ gensOf 2) (hl1 : l1 = 1 ∨ l1 = 2) (hl2 : l2 = 1 ∨ l2 = 2) :
    0 ≤ (mat (letterOf 0 g0) (n 0) W * Pr l1 * mat (letterOf 1 g1) (n 1) W * Pr l2 * mat (letterOf 2 g2) (n 2) W)
      1 19 := by
  by_cases hs : shOf (letterOf 0 g0) = (l1 : ℤ) - 1 ∧ shOf (letterOf 1 g1) = (l2 : ℤ) - l1 ∧
      shOf (letterOf 2 g2) = 3 - (l2 : ℤ)
  · obtain ⟨s0, s1, s2⟩ := hs
    have m1 : g1 ∈ shiftG 1 ((l2 : Int) - l1) := List.mem_filter.2 ⟨hg1, by simp [s1]⟩
    have m2 : g2 ∈ shiftG 2 (3 - (l2 : Int)) := List.mem_filter.2 ⟨hg2, by simp [s2]⟩
    have hrow : rowC g0 l1 l2 = true := by
      rcases hl1 with rfl | rfl <;> rcases hl2 with rfl | rfl
      · exact List.all_eq_true.1 c11_all g0 (List.mem_filter.2 ⟨hg0, by simp [s0]⟩)
      · exact List.all_eq_true.1 c12_all g0 (List.mem_filter.2 ⟨hg0, by simp [s0]⟩)
      · exact List.all_eq_true.1 c21_all g0 (List.mem_filter.2 ⟨hg0, by simp [s0]⟩)
      · exact List.all_eq_true.1 c22_all g0 (List.mem_filter.2 ⟨hg0, by simp [s0]⟩)
    exact ok3C_sound g0 g1 g2 l1 l2 hg0 hg1 hg2 (rowC_sound g0 l1 l2 hrow g1 m1 g2 m2) n hn W hW
  · have hlev : levN (1 : Fin 20).val = 1 := by decide
    rw [gen3_zero 0 (by norm_num) g0 g1 g2 l1 l2 1 hg0 hg1 hg2 _ _ _ W (by
      rw [hlev]; push_cast; by_contra h; push Not at h; exact hs ⟨h.1, h.2.1, h.2.2⟩)]

/-- **Proposition S150, closed paths of three tiers** -/
theorem closed3 (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ) (hW : WstarT (fun u => (N u : ℝ)) 3 ≤ W) (w : ℕ → ℕ)
    (hv : Valid true 3 w) (hc : Connected true 3 w) : 0 ≤ val true 3 N W w := by
  have hn : ∀ u, (1 : ℝ) ≤ N u := fun u => by exact_mod_cast hN u
  have h0 := H0_T3 (fun u => (N u : ℝ)) hn W hW
  exact piece3 true N hN W (h0 0 (by norm_num)) (h0 1 (by norm_num)) (h0 2 (by norm_num))
    (fun g0 hg0 g1 hg1 g2 hg2 l1 l2 hl1 hl2 => gen3C (fun u => (N u : ℝ)) hn W hW g0 g1 g2 l1 l2 hg0 hg1 hg2 hl1 hl2)
    w hv hc

end EL.Short
