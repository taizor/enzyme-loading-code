/-
  Phase 11 (continued, B3): the threshold forms z − b0 ≥ 0 and z − bL2 ≥ 0 (`formsG`, indices 5 and 2) in cut quantities.
  They involve n(m+1), n₀, S₀, S₁ separately; only n₀/(n₀+1) ≥ 1/2 and n(m+1)/(n(m+1)+1) ≥ 1/2 are used:
    m even: 2(b+1)(c+1) Z + (b+1)(2X − Π) + 2b(c+1) ≤ 2(W+1)      (`b0_even`)
    m odd:  (b+1)(c+1)(2X − Π) + 2(b+1) Z + 2b(c+1) ≤ 2(W+1)      (`b0_odd`)
    both:   (b+1)(c+2) Π + 2b(c+1) ≤ 2(W+1)                       (`bL2_cut`)
  with b = n(m+2), c = n(m+3), Π, X, Z at t = m+1 and W ≥ W*_{m+4}.  No integrality is used.
-/
import EnzymeLoadingLean.ULowDom

namespace EL.ULowDom
open EL EL.S88 EL.Path EL.S88Asm Expr

private theorem prep (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) :
    PiT n m = (n 0 + 1) * (1 + S0r n m + S1r n m) ∧ XT n m = PiT n m + S0r n m ∧
      ZT n m = n 0 * (1 + S0r n m + S1r n m) + S1r n m ∧ Pim n m = 1 + S0r n m + S1r n m := by
  have hPi : PiT n m = (n 0 + 1) * Pim n m := by unfold PiT Pim; exact prI_zero n (m + 1) (by omega)
  obtain ⟨-, -, -, -, eS0, eS1, -⟩ := eval_base n m W
  obtain ⟨hPp, hXp, hZp⟩ := cut_m n m W
  have hS : XT n m = PiT n m + S0r n m := by rw [← hXp, ← hPp]; simp only [Expr.eval_add', eS0]
  have hE : ZT n m = n 0 * Pim n m + S1r n m := by
    unfold ZT; rw [WSI_bot_zero n _ (m + 1) (by omega)]; simp [evenW, S1r, Pim, show Even 0 from ⟨0, rfl⟩]
  have hP' : PiT n m = (n 0 + 1) * (1 + S0r n m + S1r n m) := by
    rw [← hPp]; simp [PpE, PiE, n0E, S0, S1, N0, regionPt, rx]
  have hPim : Pim n m = 1 + S0r n m + S1r n m := by
    have h0 : (n 0 + 1) ≠ 0 := by linarith [hn 0]
    exact mul_left_cancel₀ h0 (by rw [← hPi, hP'])
  exact ⟨hP', hS, by rw [hE, hPim], hPim⟩

private theorem S_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    0 ≤ S0r n m ∧ 0 ≤ S1r n m := by
  obtain ⟨hx, -⟩ := region_and_G_all n m hn W hW
  obtain ⟨-, -, -, -, eS0, eS1, -⟩ := eval_base n m W
  exact ⟨by rw [← eS0]; simpa [S0] using hx 4, by rw [← eS1]; simpa [S1] using hx 5⟩

theorem b0_even (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (hm : Even m) :
    2 * (n (m + 2) + 1) * (n (m + 3) + 1) * ZT n (m + 1) + (n (m + 2) + 1) * (2 * XT n (m + 1) - PiT n (m + 1)) +
      2 * n (m + 2) * (n (m + 3) + 1) ≤ 2 * (W + 1) := by
  obtain ⟨-, hG⟩ := region_and_G_all n m hn W hW
  have h1 : decide (Odd m) = false := by simp [Nat.not_odd_iff_even.2 hm]
  rw [h1] at hG
  have h5 := hG ((formsG false)[5]'(by simp [formsG, F, forms])) (List.getElem_mem _)
  simp [formsG, F, forms, A, B, C, N0, S0, S1, w, regionPt, rx] at h5
  rw [betaL1_even m hm] at h5
  obtain ⟨hP', hS, hE, hPim⟩ := prep n hn m W
  obtain ⟨hs0, hs1⟩ := S_nonneg n hn m W hW
  rw [hPim] at h5
  rw [XT_succ, ZT_succ, PiT_succ, hS, hE, hP']
  simp [hm.add_one, Nat.not_even_iff_odd.2 hm.add_one]
  have hint : 0 ≤ (n (m + 2) + 1) * (n (m + 1) + 1) * (1 + S0r n m + S1r n m) * (n 0 - 1) := by
    have := hn 0; have := hn (m + 1); have := hn (m + 2); positivity
  ring_nf at h5 hint ⊢
  linarith

theorem b0_odd (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (hm : Odd m) :
    (n (m + 2) + 1) * (n (m + 3) + 1) * (2 * XT n (m + 1) - PiT n (m + 1)) + 2 * (n (m + 2) + 1) * ZT n (m + 1) +
      2 * n (m + 2) * (n (m + 3) + 1) ≤ 2 * (W + 1) := by
  obtain ⟨-, hG⟩ := region_and_G_all n m hn W hW
  have h1 : decide (Odd m) = true := by simp [hm]
  rw [h1] at hG
  have h5 := hG ((formsG true)[5]'(by simp [formsG, F, forms])) (List.getElem_mem _)
  simp [formsG, F, forms, A, B, C, N0, S0, S1, w, regionPt, rx] at h5
  rw [betaL1_eq m hm] at h5
  obtain ⟨hP', hS, hE, hPim⟩ := prep n hn m W
  obtain ⟨hs0, hs1⟩ := S_nonneg n hn m W hW
  rw [hPim] at h5
  rw [XT_succ, ZT_succ, PiT_succ, hS, hE, hP']
  have ho : ¬ Odd (m + 1) := Nat.not_odd_iff_even.2 hm.add_one
  simp [hm.add_one, ho]
  have hint : 0 ≤ (n (m + 2) + 1) * (n (m + 3) + 1) * (n (m + 1) + 1) * (1 + S0r n m + S1r n m) * (n 0 - 1) := by
    have := hn 0; have := hn (m + 1); have := hn (m + 2); have := hn (m + 3); positivity
  ring_nf at h5 hint ⊢
  linarith

theorem bL2_cut (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    (n (m + 2) + 1) * (n (m + 3) + 2) * PiT n (m + 1) + 2 * n (m + 2) * (n (m + 3) + 1) ≤ 2 * (W + 1) := by
  obtain ⟨-, hG⟩ := region_and_G_all n m hn W hW
  obtain ⟨hP', hS, hE, hPim⟩ := prep n hn m W
  obtain ⟨hs0, hs1⟩ := S_nonneg n hn m W hW
  have ha := hn (m + 1); have hb := hn (m + 2); have hc := hn (m + 3); have h0 := hn 0
  rw [PiT_succ, hP']
  rcases Nat.even_or_odd m with hm | hm
  · have h1 : decide (Odd m) = false := by simp [Nat.not_odd_iff_even.2 hm]
    rw [h1] at hG
    have h2 := hG ((formsG false)[2]'(by simp [formsG, F, forms])) (List.getElem_mem _)
    simp [formsG, F, forms, A, B, C, N0, S0, S1, w, regionPt, rx] at h2
    rw [betaL1_even m hm, hPim] at h2
    have hint1 : 0 ≤ (n (m + 2) + 1) * (n (m + 3) + 2) * (n 0 + 1) * (1 + S0r n m + S1r n m) * (n (m + 1) - 1) := by
      positivity
    have hint2 : 0 ≤ n (m + 1) * (S0r n m + 1) * (n (m + 2) + 1) * n (m + 3) := by positivity
    ring_nf at h2 hint1 hint2 ⊢
    linarith
  · have h1 : decide (Odd m) = true := by simp [hm]
    rw [h1] at hG
    have h2 := hG ((formsG true)[2]'(by simp [formsG, F, forms])) (List.getElem_mem _)
    simp [formsG, F, forms, A, B, C, N0, S0, S1, w, regionPt, rx] at h2
    rw [betaL1_eq m hm, hPim] at h2
    have hint1 : 0 ≤ (n (m + 2) + 1) * (n (m + 3) + 2) * (n 0 + 1) * (1 + S0r n m + S1r n m) * (n (m + 1) - 1) := by
      positivity
    have hint2 : 0 ≤ n (m + 1) * S0r n m * (n (m + 2) + 1) * n (m + 3) := by positivity
    ring_nf at h2 hint1 hint2 ⊢
    linarith

end EL.ULowDom
