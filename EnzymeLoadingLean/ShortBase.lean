/-
  Phase 23: the small pieces of the induction of Proposition S58 (supplement S3.11, the proof of Theorem S151).

  * `open_len1`: an open-start path of one tier (a last letter from the level-0 state to the final state) has a
    value ≥ 0 for W ≥ 2n − 1 (the 26 last letters with this entry; kernel check `last0_ok`).
  * `H0_T3`: on a three-tier path, W ≥ W* gives W ≥ 2 n_t − 1 on every tier (the forms of tiers 0, 1 and the last
    form; for T ≥ 4 this is `EL.Cone.generator_domain`).
  * `S60_thr` (Proposition S60): an open-start piece on tiers a, …, a + T − 1 (a ≥ 1, T ≥ 2) of a path with L tiers has
    W*(n_{a−1}, n_a, …, n_{a+T−1}) ≤ W*(n_0, …, n_{L−1}) (Proposition S59 for the sub-path with one more tier in front).
-/
import EnzymeLoadingLean.S58Inst

namespace EL.S58
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen EL.Path

/-- the entries level 0 → final of the last letters are ≥ 0 on the domain -/
def last0OK : Bool := TierDB.lastL.all (fun L => allNonneg (substN (entryP L 0 19)))

theorem last0_ok : last0OK = true := by decide +kernel

theorem last_zero_nonneg (g : ℕ) (n W : ℝ) (hn : 1 ≤ n) (hW : 2 * n - 1 ≤ W) : 0 ≤ ev (letterOf 2 g) n W 0 19 := by
  by_cases hg : g < cntOf 2
  · have hmem : letterOf 2 g ∈ TierDB.lastL := letterOf_mem 2 (by norm_num) g hg
    have h := List.all_eq_true.1 last0_ok _ hmem
    unfold ev; rw [eval_domain]
    exact Poly.eval_nonneg _ (xs_nonneg _ _ (by linarith) (by linarith)) _ h
  · have : letterOf 2 g = [] := by
      rw [letterOf_eq]; exact List.getD_eq_default _ _ (by rw [cntOf_len 2 (by norm_num)]; omega)
    rw [this]; simp [ev, entryP, Poly.eval]

/-- **open-start paths of one tier** -/
theorem open_len1 (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ) (hW : 2 * (N 0 : ℝ) - 1 ≤ W) (w : ℕ → ℕ) :
    0 ≤ val false 1 N W w := by
  have hn : (1 : ℝ) ≤ N 0 := by exact_mod_cast hN 0
  unfold val
  simp only [prodFrom, one_mul, zero_add, tierMat, letAt, startSt, Bool.false_eq_true, ↓reduceIte]
  have ht : tierType false 1 0 = 2 := by decide
  rw [ht]
  have := last_zero_nonneg (w 0) (N 0) W hn hW
  simpa [mat, ev] using this

/-- **(H0) for three tiers** -/
theorem H0_T3 (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (W : ℝ) (hW : WstarT n 3 ≤ W) : ∀ t < 3, 2 * n t - 1 ≤ W := by
  have hW' : WstarOdd n 2 ≤ W := by
    unfold WstarT at hW; rw [if_pos (by decide)] at hW; simpa using hW
  intro t ht
  have hle := le_WstarL (betaLast n 2, deltaLast n 2) ((Finset.range 2).toList.map (fun i => (beta n 2 i, delta n 2 i)))
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
  · have h := hle (beta n 2 0, delta n 2 0) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨0, by simp, rfl⟩))
    have hb := z_ge_beta_of_ge _ _ W (delta_le_beta n 2 hn 0 (by norm_num)) (le_trans h hW')
    linarith [beta_ge n hn 2 0]
  · have h := hle (beta n 2 1, delta n 2 1) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨1, by simp, rfl⟩))
    have hb := z_ge_beta_of_ge _ _ W (delta_le_beta n 2 hn 1 (by norm_num)) (le_trans h hW')
    linarith [beta_ge n hn 2 1]
  · have h := hle (betaLast n 2, deltaLast n 2) List.mem_cons_self
    have hb := z_ge_beta_of_ge _ _ W (deltaLast_le_betaLast n 2 hn le_rfl) (le_trans h hW')
    have e : betaLast n 2 = n 0 * ((n 1 + 1) * (n 2 + 1)) + n 2 * (2 * n 1 + 1) := by
      simp [betaLast, eL, P, prI, Finset.prod_Ico_succ_top, Finset.sum_filter, Finset.sum_range_succ]
    have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
    have : 0 ≤ n 0 * ((n 1 + 1) * (n 2 + 1)) := by positivity
    nlinarith

/-- **Proposition S60** (the threshold of an open-start piece) -/
theorem S60_thr (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (L a T : ℕ) (ha : 1 ≤ a) (hT : 2 ≤ T) (hle : a + T ≤ L) :
    WstarT (fun u => n (u + (a - 1))) (T + 1) ≤ WstarT n L :=
  EL.H1.S59_sub n hn (a - 1) (T + 1) L (by omega) (by omega)

end EL.S58
