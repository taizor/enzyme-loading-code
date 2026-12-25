/-
  Phase 43: **the safe side at the level of the transfer matrices** (M1).

  `safe_transfer`: a closed path of T ≥ 3 tiers with integer sizes ≥ 1 and W ≥ W*(n₀, …, n_{T-1}): the value of EVERY word
  of the stored letters is ≥ 0 (connected or not).  `safe_transfer2`: T = 2 with W + 1 ≥ 3 n₀ (n₁ + 1) + 2 n₁.
  Proof: Proposition S58 (`EL.S58.reduction`); the pieces are closed prefixes (`closed2`, `closed3`, `closed_all`) and
  open-start pieces (`open_len1`, `open2`, `open3`, `open_all`), with the thresholds of Propositions S59 and S60.
-/
import EnzymeLoadingLean.ClosedAll
import EnzymeLoadingLean.S149
import EnzymeLoadingLean.Short2K
import EnzymeLoadingLean.Short3CK
import EnzymeLoadingLean.Short3OK

set_option Elab.async false

namespace EL.Safe
open EL EL.S58 EL.Path EL.Words

/-- the rule forms of a three-tier path -/
theorem beta3 (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (W : ℝ) (hW : WstarT n 3 ≤ W) (i : ℕ) (hi : i < 2) : beta n 2 i ≤ W + 1 := by
  apply z_ge_beta_of_ge _ _ _ (delta_le_beta n 2 hn i hi)
  refine le_trans ?_ hW
  unfold WstarT; rw [if_pos (by decide)]
  exact EL.H1.le_WstarOdd_rule n 2 i hi

theorem beta3_0 (n : ℕ → ℝ) : beta n 2 0 = n 0 * ((n 1 + 1) * (n 2 + 2)) + n 1 * (n 2 + 1) := by
  simp [beta, c, d, Pi, M, P, prI, Finset.prod_Ico_succ_top, Finset.sum_Ico_succ_top]
theorem beta4_0 (n : ℕ → ℝ) : beta n 3 0 = n 0 * ((n 1 + 1) * (n 2 + 1) * (n 3 + 2)) + n 1 * (n 2 + 1) + n 2 * (n 3 + 1) := by
  simp [beta, c, d, Pi, M, P, prI, Finset.prod_Ico_succ_top, Finset.sum_Ico_succ_top]; ring

section
variable (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ)
include hN

/-- closed prefixes -/
theorem closed_piece (L : ℕ) (hW : WstarT (fun u => (N u : ℝ)) L ≤ W) (h3 : 3 ≤ L) (T : ℕ) (hT : T ≤ L) (w : ℕ → ℕ)
    (hv : Valid true T w) (hc : Connected true T w) : 0 ≤ val true T N W w := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  have h2 : 2 ≤ T := hv.2.1 rfl
  rcases (show T = 2 ∨ T = 3 ∨ 4 ≤ T by omega) with rfl | rfl | h
  · have hb := beta3 _ hn W (le_trans (EL.H1.S59_prefix _ hn 3 L le_rfl h3) hW) 0 (by norm_num)
    rw [beta3_0] at hb
    have a0 := hn 0; have a1 := hn 1; have a2 := hn 2
    simp only at a0 a1 a2 hb
    refine EL.Short.closed2 N hN W ?_ w hv hc
    have k1 : (N 0 : ℝ) * ((N 1 + 1) * 3) ≤ N 0 * ((N 1 + 1) * (N 2 + 2)) := by gcongr; linarith
    have k2 : (N 1 : ℝ) * 2 ≤ N 1 * (N 2 + 1) := by gcongr; linarith
    linarith
  · exact EL.Short.closed3 N hN W (le_trans (EL.H1.S59_prefix _ hn 3 L le_rfl hT) hW) w hv hc
  · obtain ⟨m, rfl⟩ : ∃ m, T = m + 4 := ⟨T - 4, by omega⟩
    exact EL.ClosedAll.closed_all N hN m W (le_trans (EL.H1.S59_prefix _ hn _ L (by omega) hT) hW) w hv hc

/-- open-start pieces of a closed path -/
theorem open_piece (L : ℕ) (hW : WstarT (fun u => (N u : ℝ)) L ≤ W) (hWL : ∀ u < L, 2 * (N u : ℝ) - 1 ≤ W) (a : ℕ) (ha : 1 ≤ a) (T : ℕ)
    (hT : a + T ≤ L) (w : ℕ → ℕ) (hv : Valid false T w) (hc : Connected false T w) :
    0 ≤ val false T (fun u => N (u + a)) W w := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  have h1 : 1 ≤ T := hv.1
  have hn' : ∀ u, 1 ≤ (fun u => (N (u + (a - 1)) : ℝ)) u := fun u => Nat.one_le_cast.2 (hN _)
  have thr : 2 ≤ T → WstarT (fun u => (N (u + (a - 1)) : ℝ)) (T + 1) ≤ W := fun h =>
    le_trans (S60_thr (fun u => (N u : ℝ)) hn L a T ha h hT) hW
  have e : ∀ u, N (u + 1 + (a - 1)) = N (u + a) := fun u => by congr 1; omega
  rcases (show T = 1 ∨ T = 2 ∨ T = 3 ∨ 4 ≤ T by omega) with rfl | rfl | rfl | h
  · exact open_len1 _ (fun u => hN _) W (hWL _ (by omega)) w
  · have hb := beta3 _ hn' W (thr le_rfl) 0 (by norm_num)
    rw [beta3_0] at hb
    have a0 := hn' 0; have a1 := hn' 1; have a2 := hn' 2
    simp only at a0 a1 a2 hb
    refine EL.Short.open2 _ (fun u => hN _) W ?_ w hv hc
    have e0 : N (1 + (a - 1)) = N (0 + a) := e 0
    have e1 : N (2 + (a - 1)) = N (1 + a) := e 1
    rw [e0] at a1 hb; rw [e1] at a2 hb
    have k : 1 * (((N (0 + a) : ℝ) + 1) * (N (1 + a) + 2)) ≤ N (0 + (a - 1)) * ((N (0 + a) + 1) * (N (1 + a) + 2)) :=
      mul_le_mul_of_nonneg_right a0 (by positivity)
    linarith
  · have hb := EL.S92.beta_le_W _ hn' 0 W (thr (by norm_num)) 0 (by norm_num)
    rw [beta4_0] at hb
    have a0 := hn' 0
    simp only at a0 hb
    refine EL.Short.open3 _ (fun u => hN _) W ?_ w hv hc
    have e0 : N (1 + (a - 1)) = N (0 + a) := e 0
    have e1 : N (2 + (a - 1)) = N (1 + a) := e 1
    have e2 : N (3 + (a - 1)) = N (2 + a) := e 2
    rw [e0, e1, e2] at hb
    have k : 1 * (((N (0 + a) : ℝ) + 1) * (N (1 + a) + 1) * (N (2 + a) + 2)) ≤
        N (0 + (a - 1)) * ((N (0 + a) + 1) * (N (1 + a) + 1) * (N (2 + a) + 2)) := mul_le_mul_of_nonneg_right a0 (by positivity)
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, T = m + 4 := ⟨T - 4, by omega⟩
    have := EL.S149.open_all m (fun u => N (u + (a - 1))) (fun u => hN _) W w hv hc (thr (by omega))
    simpa only [e] using this

/-- **the safe side for the transfer matrices, T ≥ 3**: every word of a closed path has value ≥ 0 for W ≥ W* -/
theorem safe_transfer (T : ℕ) (hT : 3 ≤ T) (hW : WstarT (fun u => (N u : ℝ)) T ≤ W) (w : ℕ → ℕ) (hv : Valid true T w) :
    0 ≤ val true T N W w := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  have hWL : ∀ u < T, 2 * (N u : ℝ) - 1 ≤ W := by
    intro u hu
    rcases (show T = 3 ∨ 4 ≤ T by omega) with rfl | h
    · exact H0_T3 (fun u => (N u : ℝ)) hn W hW u hu
    · exact le_trans (H0_WstarT N hN T h u hu) hW
  have := reduction true T N W hN hWL (fun cl a T' w' hp hv' hc => by
    cases cl
    · exact open_piece N hN W T hW hWL a (hp.2.2 rfl rfl) T' hp.1 w' hv' hc
    · obtain ⟨-, rfl⟩ := hp.2.1 rfl
      exact closed_piece N hN W T hW hT T' (by have := hp.1; omega) w' hv' hc) true 0 T w ⟨by omega, fun _ => ⟨rfl, rfl⟩, by simp⟩ hv
  simpa using this

/-- **T = 2**: W + 1 ≥ 3 n₀ (n₁ + 1) + 2 n₁ -/
theorem safe_transfer2 (hW : 3 * (N 0 : ℝ) * (N 1 + 1) + 2 * N 1 - 1 ≤ W) (w : ℕ → ℕ) (hv : Valid true 2 w) :
    0 ≤ val true 2 N W w := by
  have a0 : (1 : ℝ) ≤ N 0 := by exact_mod_cast hN 0
  have a1 : (1 : ℝ) ≤ N 1 := by exact_mod_cast hN 1
  have hWL : ∀ u < 2, 2 * (N u : ℝ) - 1 ≤ W := by
    intro u hu; interval_cases u <;> nlinarith
  have := reduction true 2 N W hN hWL (fun cl a T' w' hp hv' hc => by
    cases cl
    · have h1 := hp.2.2 rfl rfl
      have h2 := hp.1
      have h3 := hv'.1
      obtain rfl : T' = 1 := by omega
      exact open_len1 _ (fun u => hN _) W (hWL _ (by omega)) w'
    · obtain ⟨-, rfl⟩ := hp.2.1 rfl
      have h2 := hv'.2.1 rfl
      have h1 := hp.1
      obtain rfl : T' = 2 := by omega
      exact EL.Short.closed2 N hN W hW w' hv' hc) true 0 2 w ⟨by omega, fun _ => ⟨rfl, rfl⟩, by simp⟩ hv
  simpa using this
end

end EL.Safe
