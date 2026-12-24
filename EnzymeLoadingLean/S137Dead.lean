/-
  Phase 33: the stop coefficients at the cut L - 1 (dead words of Proposition S137).

  With L = m + 3, a, b, c = n_{m+1}, n_{m+2}, n_{m+3}, z = W + 1, x = (c + 1)(W + 2) - 1 and A₂ = Am τ (m + 2), for every
  stop tier τ ≤ L - 1 = m + 2:  A₂ · x ≤ z²  (`A2_bound`), from Q(β_τ, δ_τ, W) ≥ 0 (W ≥ W*):
  * τ ≤ m: A₂ = (a + 1)(b + 1) Am τ m + b and `Q_link`;
  * τ = m + 1, m + 2: β_τ = δ_τ + c A₂ and A₂ ≤ δ_τ (Theorem 25 forms directly).
  The stop tier disappears: a dead word of a U part u ≥ 0 has value ≥ s_f - A₂ M ≥ s_f - M z² / x.
-/
import EnzymeLoadingLean.S92

namespace EL.S92
open Finset EL.Path EL.PrefixKP EL.S91

variable (n : ℕ → ℝ)

theorem Am_m2 (τ m : ℕ) (hτ : τ ≤ m) :
    Am n τ (m + 2) = (n (m + 1) + 1) * (n (m + 2) + 1) * Am n τ m + n (m + 2) := by
  rw [Am_succ n τ (m + 1) (by omega), Ap_succ n τ m hτ]; ring

theorem link_m2 (hn : ∀ u, 1 ≤ n u) (m : ℕ) :
    beta n (m + 3) (m + 2) = delta n (m + 3) (m + 2) + n (m + 3) * Am n (m + 2) (m + 2) ∧
      Am n (m + 2) (m + 2) ≤ delta n (m + 3) (m + 2) := by
  have hc := (cd_bounds n hn (m + 2)).1
  have hb := hn (m + 2)
  have hM : M n (m + 3) (m + 2) = 1 := by unfold M; exact prI_self n _
  have hP : P n (m + 3) (m + 3) = n (m + 3) + 1 := by
    unfold P; rw [prI_succ n (m + 3) (m + 3) (by omega), prI_self]; ring
  have hS : ∑ j ∈ Ico (m + 2 + 1) (m + 3), n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j)
      = 0 := by simp
  have hPi : Pi n (m + 2) = c n (m + 2) + d n (m + 2) := by unfold c; ring
  rw [Am_self]; unfold sc
  constructor
  · unfold beta delta; rw [hS, hM, hP, hPi]; ring
  · unfold delta; rw [hM, hPi]; nlinarith

theorem link_m1 (hn : ∀ u, 1 ≤ n u) (m : ℕ) :
    beta n (m + 3) (m + 1) = delta n (m + 3) (m + 1) + n (m + 3) * Am n (m + 1) (m + 2) ∧
      Am n (m + 1) (m + 2) ≤ delta n (m + 3) (m + 1) := by
  have hc := (cd_bounds n hn (m + 1)).1
  have ha := hn (m + 1)
  have hb := hn (m + 2)
  have hM : M n (m + 3) (m + 1) = n (m + 2) + 1 := by
    unfold M; rw [show m + 3 = m + 2 + 1 by omega, prI_succ n (m + 1 + 1) (m + 2) (by omega), prI_self]; ring
  have hP : P n (m + 3) (m + 2) = (n (m + 2) + 1) * (n (m + 3) + 1) := by
    unfold P; rw [prI_succ n (m + 2) (m + 3) (by omega), prI_succ n (m + 2) (m + 2) (by omega), prI_self]; ring
  have hP3 : P n (m + 3) (m + 3) = n (m + 3) + 1 := by
    unfold P; rw [prI_succ n (m + 3) (m + 3) (by omega), prI_self]; ring
  have hS : ∑ j ∈ Ico (m + 1 + 1) (m + 3), n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j)
      = n (m + 2) * (n (m + 3) + 1) := by
    rw [show m + 1 + 1 = m + 2 by omega, show m + 3 = m + 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      Finset.Ico_self, Finset.sum_empty, if_pos (by omega), show m + 2 + 1 = m + 3 by omega, hP3]; ring
  have hPi : Pi n (m + 1) = c n (m + 1) + d n (m + 1) := by unfold c; ring
  have hA : Am n (m + 1) (m + 2) = (n (m + 2) + 1) * sc n (m + 1) + n (m + 2) := by
    rw [Am_succ n (m + 1) (m + 1) le_rfl, Ap_self]
  rw [hA]; unfold sc
  constructor
  · unfold beta delta; rw [hS, hM, show m + 1 + 1 = m + 2 by omega, hP, hPi]; ring
  · unfold delta; rw [hM, hPi]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n (m + 2) + 1)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ n (m + 1)) (by linarith : (0 : ℝ) ≤ c n (m + 1)))]

theorem Qtau_nonneg' (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (τ : ℕ) (hτ : τ < m + 3) :
    0 ≤ Q (beta n (m + 3) τ) (delta n (m + 3) τ) W := by
  apply Q_nonneg_of_ge
  refine le_trans ?_ hW
  unfold WstarT; rw [show m + 4 - 1 = m + 3 by omega]
  split_ifs
  · exact EL.H1.le_WstarOdd_rule n (m + 3) τ hτ
  · exact EL.H1.le_WstarEven_rule n (m + 3) τ hτ

/-- **the stop coefficients at the cut L - 1**: A₂ · x ≤ z² for every stop tier τ ≤ m + 2 -/
theorem A2_bound (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (τ : ℕ) (hτ : τ ≤ m + 2) :
    Am n τ (m + 2) * ((n (m + 3) + 1) * (W + 2) - 1) ≤ (W + 1) ^ 2 := by
  obtain ⟨h1, -, -, h4, -⟩ := S89_all n m hn W hW
  have ha := hn (m + 1); have hb := hn (m + 2); have hc := hn (m + 3)
  have hP := PiT_pos n hn m
  have hW0 : 0 ≤ W + 1 := by
    have e1 : 0 ≤ 2 * (n (m + 2) * (n (m + 3) + 2)) * (n (m + 1) + 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))) (by linarith)
    have e2 : 0 ≤ n (m + 2) * n (m + 3) := mul_nonneg (by linarith) (by linarith)
    linarith
  rcases (show τ ≤ m ∨ τ = m + 1 ∨ τ = m + 2 by omega) with h | rfl | rfl
  · have hQ := Qtau_nonneg n m W hW τ h
    rw [Q_link n τ m h W] at hQ
    have hB := Bp_nonneg n hn τ m
    have e1 : 0 ≤ (n (m + 2) + 1) * (n (m + 1) + 1) * Bp n τ m * (W + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hB) hW0
    have e2 : 0 ≤ (n (m + 2) + 1) * n (m + 1) * (W + 1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hW0
    rw [Am_m2 n τ m h]; nlinarith
  · obtain ⟨hbd, hle⟩ := link_m1 n hn m
    have hQ := Qtau_nonneg' n m W hW (m + 1) (by omega)
    rw [Q, hbd] at hQ
    have : Am n (m + 1) (m + 2) * (W + 1) ≤ delta n (m + 3) (m + 1) * (W + 1) := mul_le_mul_of_nonneg_right hle hW0
    nlinarith
  · obtain ⟨hbd, hle⟩ := link_m2 n hn m
    have hQ := Qtau_nonneg' n m W hW (m + 2) (by omega)
    rw [Q, hbd] at hQ
    have : Am n (m + 2) (m + 2) * (W + 1) ≤ delta n (m + 3) (m + 2) * (W + 1) := mul_le_mul_of_nonneg_right hle hW0
    nlinarith

end EL.S92
