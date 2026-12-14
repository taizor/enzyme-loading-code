-- Refutation (Phase 05): the carriers (g = -(n+1)) are needed: h_1(-1, 0) ≤ c1 is false on the all-ones path
-- (h_1(-1, 0) ≥ c2 = 2 h_0(1, 0) + 1 = 5 > c1 = h_0(-1, 0) - 1 = 0).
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

theorem refute : ¬ hT n1 1 (-1, 0) ≤ c1 n1 0 (-1, 0) := by
  intro h
  have hc2 := c2_le n1 hn1 0 (-1, 0)
  simp only [c1, c2, c1t, mn, Prod.neg_mk, neg_neg, neg_zero] at h hc2
  rw [h0_me1 n1 hn1] at h; rw [h0_e1 n1 hn1] at hc2
  simp [n1] at h hc2; norm_num at h hc2; linarith
