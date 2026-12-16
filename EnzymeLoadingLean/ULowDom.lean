/-
  Phase 11 (B3): domain constraints on the actual path at the cut t = m + 1, beyond the region of Phase 10.

  * `Zhalf`: Π_t ≤ 2 Z_t for every t (Z_t ≥ n₀ Π_t / (n₀ + 1)).
  * `Xq_one`: 1 ≤ X_t − Π_t for t ≥ 1.
  * `bL_link`: the threshold form z − bL ≥ 0 (z = W + 1, `formsG`, index 8) in cut quantities:
      m odd  (cut parity even): (c + 1)(b + 1) Z + c (2 ((b + 1)(X − Π) + b) + 1) ≤ W + 1,
      m even (cut parity odd):  c (b + 1) X + Z + c ≤ W + 1.
  * `W_link_odd`: for odd m, 2 b Π + b c X + b c ≤ W + 1.
  Here b = n (m + 2), c = n (m + 3), Π, X, Z at t = m + 1; W ≥ W*_{m+4}.  No integrality is used.
-/
import EnzymeLoadingLean.ULow

namespace EL.ULowDom
open EL EL.S88 EL.Path EL.S88Asm Expr

theorem Zhalf (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : ∀ t, PiT n t ≤ 2 * ZT n t
  | 0 => by obtain ⟨hP, -, hZ⟩ := XZ_init n; rw [hP, hZ]; linarith [hn 0]
  | t + 1 => by
    have ih := Zhalf n hn t
    rw [PiT_succ, ZT_succ]
    have h1 := hn (t + 1)
    have : 0 ≤ (if Even (t + 1) then n (t + 1) else 0) := by split_ifs <;> linarith
    nlinarith

theorem Xq_one (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : ∀ t, 1 ≤ t → 1 ≤ XT n t - PiT n t
  | 0, h => absurd h (by norm_num)
  | 1, _ => by
    rw [XT_succ, PiT_succ]; obtain ⟨hP, hX, -⟩ := XZ_init n
    rw [hP, hX]; simp; linarith [hn 1]
  | t + 2, _ => by
    have ih := Xq_one n hn (t + 1) (by omega)
    rw [XT_succ, PiT_succ]
    have h1 := hn (t + 2)
    have : 0 ≤ (if Odd (t + 2) then n (t + 2) else 0) := by split_ifs <;> linarith
    nlinarith

/-- the threshold form z − bL ≥ 0 at the cut, m even (cut parity odd) -/
theorem bL_even (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (hm : Even m) :
    n (m + 3) * (n (m + 2) + 1) * XT n (m + 1) + ZT n (m + 1) + n (m + 3) ≤ W + 1 := by
  obtain ⟨-, hG⟩ := region_and_G_all n m hn W hW
  have h1 : decide (Odd m) = false := by simp [Nat.not_odd_iff_even.2 hm]
  rw [h1] at hG
  have h8 := hG ((formsG false)[8]'(by simp [formsG, F, forms])) (List.getElem_mem _)
  simp [formsG, F, forms, A, B, C, N0, S0, S1, w, regionPt, rx] at h8
  rw [betaL1_even m hm] at h8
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
  rw [XT_succ, ZT_succ, hS, hE, hPi]
  simp [hm.add_one, Nat.not_even_iff_odd.2 hm.add_one]
  rw [hPim]; rw [hPim] at h8
  ring_nf at h8 ⊢
  linarith

/-- the threshold form z − bL ≥ 0 at the cut, m odd (cut parity even) -/
theorem bL_odd (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (hm : Odd m) :
    (n (m + 3) + 1) * (n (m + 2) + 1) * ZT n (m + 1) +
      n (m + 3) * (2 * ((n (m + 2) + 1) * (XT n (m + 1) - PiT n (m + 1)) + n (m + 2)) + 1) ≤ W + 1 := by
  obtain ⟨-, hG⟩ := region_and_G_all n m hn W hW
  have h1 : decide (Odd m) = true := by simp [hm]
  rw [h1] at hG
  have h8 := hG ((formsG true)[8]'(by simp [formsG, F, forms])) (List.getElem_mem _)
  simp [formsG, F, forms, A, B, C, N0, S0, S1, w, regionPt, rx] at h8
  rw [betaL1_eq m hm] at h8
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
  rw [XT_succ, ZT_succ, PiT_succ, hS, hE, hPi]
  have ho : Odd (m + 1) → False := fun h => (Nat.not_odd_iff_even.2 hm.add_one) h
  simp [hm.add_one, Nat.not_odd_iff_even.2 hm.add_one]
  rw [hPim]; rw [hPim] at h8
  ring_nf at h8 ⊢
  linarith

/-- the region relation with the extra term b c for m odd -/
theorem W_link_odd (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (hm : Odd m) :
    2 * n (m + 2) * PiT n (m + 1) + n (m + 2) * n (m + 3) * XT n (m + 1) + n (m + 2) * n (m + 3) ≤ W + 1 := by
  obtain ⟨hx, -⟩ := region_and_G_all n m hn W hW
  obtain ⟨eA, eB, eC, eN, eS0, eS1, ew⟩ := eval_base n m W
  have hw : 0 ≤ W + 1 - beta n (m + 3) (m + 2) := by rw [← ew]; simpa [w] using hx 6
  obtain ⟨hPp, hXp, -⟩ := cut_m n m W
  have hPi : PiT n m = (n 0 + 1) * Pim n m := by unfold PiT Pim; exact prI_zero n (m + 1) (by omega)
  have hS : XT n m = PiT n m + S0r n m := by rw [← hXp, ← hPp]; simp only [Expr.eval_add', eS0]
  rw [betaL1_eq m hm, ← hPi] at hw
  rw [XT_succ, PiT_succ, hS]
  have ho : ¬ Odd (m + 1) := Nat.not_odd_iff_even.2 hm.add_one
  simp only [ho, if_false, add_zero]
  nlinarith

end EL.ULowDom
