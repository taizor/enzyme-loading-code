-- Refutation (Phase 05): at the base t = 0 the condition b = h_0(-u) ≥ M(u) is false (u = (1, 1): h_0(-1, -1) = 0 < 1);
-- the base step must be proved separately (S64_STEP.md).
import EnzymeLoadingLean.Sided
open EL.S64 EL.Support EL.Cones EL.Path
noncomputable def nA : ℕ → ℝ := fun t => if t = 0 then 1 else 2
theorem hnA : ∀ s, 1 ≤ nA s := by intro s; unfold nA; split_ifs <;> norm_num
noncomputable def n1 : ℕ → ℝ := fun _ => 1
theorem hn1 : ∀ s, 1 ≤ n1 s := by intro s; simp [n1]
-- h_0 on the axes from the initial values of the mixed-sign recurrence (x = 1, z = 0)
theorem h0_e1 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : hT n 0 (1, 0) = n 0 + 1 := by
  have := (mixed_init n hn 1 0 (by norm_num) le_rfl).1; simp at this; linarith
theorem h0_me1 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : hT n 0 (-1, 0) = n 0 := by
  have := (mixed_init n hn 1 0 (by norm_num) le_rfl).2; simp at this; linarith
-- h_1(1, 0) = max(n_1 (n_0 + 1) + n_1 + 1, (n_1 + 1) n_0)
theorem h1_e1 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : hT n 1 (1, 0) = max (n 1 * (n 0 + 1) + (n 1 + 1)) ((n 1 + 1) * n 0) := by
  have e := S64_eq n hn 0 (1, 0)
  simp only [c1t, mn, Prod.neg_mk, neg_zero] at e
  rw [e, h0_e1 n hn]
  have h0 : hT n 0 (-1, 0) = n 0 := h0_me1 n hn
  rw [h0]; norm_num
  rw [max_eq_left (by linarith [hn 1] : (0:ℝ) ≤ n 1 + 1)]

theorem refute : ¬ ∀ u : Row, Mx u ≤ hT n1 0 (-u) := by
  intro h
  have h1 := h (1, 1)
  have h2 : hT n1 0 (-1, -1) ≤ 0 := by
    apply h_le; intro p hp
    simp only [Ht, H0, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ip, n1] <;> norm_num
  simp [Mx] at h1; linarith
