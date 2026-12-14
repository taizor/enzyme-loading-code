/-
  Phase 04: region and G ≥ 0 for even T, the unified W* for every T ≥ 4 at the S88 cut, region_and_G for both
  parities, the connection to U001 and the 44 certified entries, and Lemma S89 for both parities.
-/
import EnzymeLoadingLean.BothParities

namespace EL.Path
open Finset EL EL.S88

variable (n : ℕ → ℝ) (m : ℕ)

/-- **W ≥ W*** (even T): bounds from every form, including the main and the additional last forms. -/
theorem wstar_bounds_even (hn : ∀ u, 1 ≤ n u) (hm : Even m) (W : ℝ) (hW : WstarEven n (m + 3) ≤ W) :
    (∀ i < m + 3, beta n (m + 3) i ≤ W + 1 ∧ 0 ≤ Q (beta n (m + 3) i) (delta n (m + 3) i) W) ∧
      betaMain n (m + 3) ≤ W + 1 ∧ 0 ≤ Q (betaMain n (m + 3)) (deltaMain n (m + 3)) W ∧
      betaExtra n (m + 3) ≤ W + 1 ∧ 0 ≤ Q (betaExtra n (m + 3)) (deltaExtra n (m + 3)) W := by
  have hle := le_WstarL (betaMain n (m + 3), deltaMain n (m + 3))
    ((betaExtra n (m + 3), deltaExtra n (m + 3)) ::
      (Finset.range (m + 3)).toList.map (fun i => (beta n (m + 3) i, delta n (m + 3) i)))
  have hW' : WstarL (betaMain n (m + 3), deltaMain n (m + 3))
      ((betaExtra n (m + 3), deltaExtra n (m + 3)) ::
        (Finset.range (m + 3)).toList.map (fun i => (beta n (m + 3) i, delta n (m + 3) i))) ≤ W := hW
  refine ⟨fun i hi => ?_, ?_⟩
  · have h2 : Wstar (beta n (m + 3) i) (delta n (m + 3) i) ≤ W := le_trans (hle (beta n (m + 3) i, delta n (m + 3) i) (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_range.2 hi), rfl⟩)))) hW'
    exact ⟨z_ge_beta_of_ge _ _ _ (delta_le_beta n (m + 3) hn i hi) h2, Q_nonneg_of_ge _ _ _ h2⟩
  · have hM : Wstar (betaMain n (m + 3)) (deltaMain n (m + 3)) ≤ W :=
      le_trans (hle (betaMain n (m + 3), deltaMain n (m + 3)) List.mem_cons_self) hW'
    have hE : Wstar (betaExtra n (m + 3)) (deltaExtra n (m + 3)) ≤ W :=
      le_trans (hle (betaExtra n (m + 3), deltaExtra n (m + 3)) (List.mem_cons_of_mem _ List.mem_cons_self)) hW'
    exact ⟨z_ge_beta_of_ge _ _ _ (deltaMain_le_betaMain m hm hn) hM, Q_nonneg_of_ge _ _ _ hM,
      z_ge_beta_of_ge _ _ _ (deltaExtra_le_betaExtra n (m + 3) hn (by omega)) hE, Q_nonneg_of_ge _ _ _ hE⟩

/-- **Region and G, even T** (tiers 0..m+3, m even, T = m + 4 ≥ 4). -/
theorem region_and_G_even (hn : ∀ u, 1 ≤ n u) (hm : Even m) (W : ℝ) (hW : WstarEven n (m + 3) ≤ W) :
    (∀ i, 0 ≤ regionPt n m W i) ∧ ∀ g ∈ formsG false, 0 ≤ g.eval (regionPt n m W) := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  obtain ⟨hi, hzL, hQL, -, -⟩ := wstar_bounds_even n m hn hm W hW
  obtain ⟨hz1, hQ1⟩ := hi (m + 2) (by omega)
  obtain ⟨hz2, -⟩ := hi (m + 1) (by omega)
  obtain ⟨hz0, -⟩ := hi 0 (by omega)
  have hδ1 := delta_nonneg n (m + 3) hn (m + 2)
  have hdb1 := delta_le_beta n (m + 3) hn (m + 2) (by omega)
  have hS0 : 0 ≤ S0r n m := WSI_nonneg n h0 _ (fun j => by unfold oddW; split_ifs <;> simp [h0 j]) _ _
  have hS1 : 0 ≤ S1r n m := WSI_nonneg n h0 _ (fun j => by unfold evenW; split_ifs <;> simp [h0 j]) _ _
  have hPim := Pim_eq n m
  refine ⟨fun i => ?_, ?_⟩
  · rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [regionPt, rx] <;> linarith [hn (m + 1), hn (m + 2), hn (m + 3), hn 0]
  obtain ⟨eA, eB, eC, eN, eS0, eS1, ew⟩ := eval_base n m W
  set x := regionPt n m W
  have eL1 : bL1F.eval x = beta n (m + 3) (m + 2) := by
    rw [betaL1_even m hm, hPim]
    simp only [bL1F, fbE, faE, fcE, PpE, n0E, PiE, d1F, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, eA, eB, eC, eN,
      eS0, eS1, Nat.cast_one, Nat.cast_ofNat] <;> ring
  have edL1 : dL1E.eval x = delta n (m + 3) (m + 2) := by
    rw [deltaL1_any n m, hPim]
    simp only [dL1E, fbE, faE, PpE, n0E, PiE, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, eA, eB, eN, eS0, eS1,
      Nat.cast_one, Nat.cast_ofNat] <;> ring
  have eL2 : bL2F.eval x = beta n (m + 3) (m + 1) := by
    rw [betaL2_even m hm, hPim]
    simp only [bL2F, fbE, faE, fcE, PpE, n0E, PiE, d2F, Expr.eval_add', Expr.eval_mul', Expr.eval_sub', Expr.eval_ofNat,
      eA, eB, eC, eN, eS0, eS1, Nat.cast_one, Nat.cast_ofNat] <;> ring
  have e0 : b0F.eval x = beta n (m + 3) 0 := by
    rw [beta0_even m hm, hPim]
    simp only [b0F, fbE, faE, fcE, n0E, PiE, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, eA, eB, eC, eN, eS0, eS1,
      Nat.cast_one, Nat.cast_ofNat] <;> ring
  have eL : bLF.eval x = betaMain n (m + 3) := by
    rw [betaMain_eq m hm, hPim]
    simp only [bLF, XE, ZE, fbE, faE, fcE, ZpE, PpE, n0E, PiE, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, eA, eB,
      eC, eN, eS0, eS1, Nat.cast_one] <;> ring
  have ebmd : bmdF.eval x = betaMain n (m + 3) - deltaMain n (m + 3) := by
    rw [betaMain_sub_deltaMain m hm, hPim]
    simp only [bmdF, XE, ZE, fbE, faE, fcE, ZpE, PpE, n0E, PiE, Expr.eval_add', Expr.eval_mul', Expr.eval_sub',
      Expr.eval_ofNat, eA, eB, eC, eN, eS0, eS1, Nat.cast_one, Nat.cast_ofNat] <;> ring
  have ez : zF.eval x = W + 1 := by simp only [zF, Expr.eval_add', eL1, ew]; ring
  have hz0' : 0 ≤ W + 1 := by linarith
  have hw : 0 ≤ W + 1 - beta n (m + 3) (m + 2) := by linarith
  rw [formsG_false]
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  have q1 : Q (beta n (m + 3) (m + 2)) (delta n (m + 3) (m + 2)) W =
      (W + 1) * (W + 1) - beta n (m + 3) (m + 2) * (W + 1 + 1) + delta n (m + 3) (m + 2) := by unfold Q; ring
  have qL : Q (betaMain n (m + 3)) (deltaMain n (m + 3)) W =
      (W + 1) * (W + 1) - betaMain n (m + 3) * (W + 1) - (betaMain n (m + 3) - deltaMain n (m + 3)) := by unfold Q; ring
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Expr.eval_sub', Expr.eval_mul', Expr.eval_add', Expr.eval_ofNat, Nat.cast_one, ez, eL1, edL1, eL2, e0,
      eL, ebmd, ew]
  · linarith
  · linarith
  · linarith
  · exact mul_nonneg hw (by linarith)
  · exact mul_nonneg hz0' (by linarith)
  · linarith
  · exact mul_nonneg hw (by linarith)
  · exact mul_nonneg hz0' (by linarith)
  · linarith
  · exact mul_nonneg hw (by linarith)
  · exact mul_nonneg hz0' (by linarith)

/-- **Unified W*** of a path with T tiers (tiers 0..T-1): the largest root of all forms of Theorem 25 — for odd T
the forms of tiers 0..L-1 and the last form; for even T also the main and the additional last forms. -/
noncomputable def WstarT (T : ℕ) : ℝ := if Odd T then WstarOdd n (T - 1) else WstarEven n (T - 1)

/-- **Region and G for every T ≥ 4** (T = m + 4; the cut parity todd = [m odd] = [T odd]). -/
theorem region_and_G_all (hn : ∀ u, 1 ≤ n u) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    (∀ i, 0 ≤ regionPt n m W i) ∧ ∀ g ∈ formsG (decide (Odd m)), 0 ≤ g.eval (regionPt n m W) := by
  unfold WstarT at hW
  rw [show m + 4 - 1 = m + 3 by omega] at hW
  rcases Nat.even_or_odd m with h | h
  · have h1 : ¬ Odd (m + 4) := by
      rw [Nat.not_odd_iff_even]; obtain ⟨k, rfl⟩ := h; exact ⟨k + 2, by ring⟩
    rw [if_neg h1] at hW
    have h2 : decide (Odd m) = false := by simp [Nat.not_odd_iff_even.2 h]
    rw [h2]; exact region_and_G_even n m hn h W hW
  · have h1 : Odd (m + 4) := by obtain ⟨k, rfl⟩ := h; exact ⟨k + 2, by ring⟩
    rw [if_pos h1] at hW
    have h2 : decide (Odd m) = true := by simp [h]
    rw [h2]; exact region_and_G n m hn h W hW

/-- **U001, both parities**: on every path with T ≥ 4 tiers, sizes ≥ 1 and W ≥ W*, some piece contains the region
point and its certified inequality s_f - bnd ≥ 0 holds there.  (The support-function bound h ≤ bnd is separate.) -/
theorem U001_all_parities_path (hn : ∀ u, 1 ≤ n u) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∃ k < 8, (∀ g ∈ (stmt uKey (decide (Odd m)) k).2, 0 ≤ g.eval (regionPt n m W)) ∧
      0 ≤ (stmt uKey (decide (Odd m)) k).1.eval (regionPt n m W) := by
  obtain ⟨hx, hG⟩ := region_and_G_all n m hn W hW
  exact C1_covered uKey _ (fun k hk x hx hB => upart_C1 _ k hk x hx hB) _ hx hG

/-- the same for every certified entry of the batch (44 U parts), both parities -/
theorem batch_all_parities_path (hn : ∀ u, 1 ≤ n u) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ e ∈ EL.S88.Batch.allEntries, ∃ k < 8,
      (∀ g ∈ (stmt (uOf e.d) (decide (Odd m)) k).2, 0 ≤ g.eval (regionPt n m W)) ∧
      0 ≤ (stmt (uOf e.d) (decide (Odd m)) k).1.eval (regionPt n m W) := by
  intro e he
  obtain ⟨hx, hG⟩ := region_and_G_all n m hn W hW
  exact C1_covered (uOf e.d) _ (fun k hk x hx hB => EL.S88.Batch.batch_C1 e he _ k hk x hx hB) _ hx hG

/-- **Lemma S89 (both parities)**: with a = n_{L-2}, b = n_{L-1}, c = n_L, κ = b (c + 2), Π' = Π_{L-3},
z = W + 1 ≥ κ (a + 1) Π' + b c, hence Π' ≤ (z - b c) / (κ (a + 1)) (κ (a + 1) > 0), z ≥ 2κ(a + 1) + b c and
z ≥ 6 Π'. -/
theorem S89_all (hn : ∀ u, 1 ≤ n u) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) * PiT n m + n (m + 2) * n (m + 3) ≤ W + 1 ∧
      0 < n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) ∧
      PiT n m ≤ (W + 1 - n (m + 2) * n (m + 3)) / (n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1)) ∧
      2 * (n (m + 2) * (n (m + 3) + 2)) * (n (m + 1) + 1) + n (m + 2) * n (m + 3) ≤ W + 1 ∧
      6 * PiT n m ≤ W + 1 := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hP2 := (XZ_bounds n hn m).1
  have ha := hn (m + 1); have hb := hn (m + 2); have hc := hn (m + 3)
  have hz : beta n (m + 3) (m + 2) ≤ W + 1 := by
    unfold WstarT at hW; rw [show m + 4 - 1 = m + 3 by omega] at hW
    split_ifs at hW with hT
    · have hm : Odd m := by
        rcases Nat.even_or_odd m with h | h
        · exfalso; obtain ⟨k, rfl⟩ := h; exact (Nat.not_odd_iff_even.2 ⟨k + 2, by ring⟩) hT
        · exact h
      exact ((wstar_bounds n m hn W hW).1 (m + 2) (by omega)).1
    · have hm : Even m := by
        rcases Nat.even_or_odd m with h | h
        · exact h
        · exfalso; obtain ⟨k, rfl⟩ := h; exact hT ⟨k + 2, by ring⟩
      exact ((wstar_bounds_even n m hn hm W hW).1 (m + 2) (by omega)).1
  have hd : 1 ≤ d n (m + 2) := by
    rcases (cd_bounds n hn (m + 2)).2 with h | h
    · omega
    · exact h
  have hβ : n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) * PiT n m + n (m + 2) * n (m + 3) ≤ beta n (m + 3) (m + 2) := by
    have hPi2 : Pi n (m + 2) = (n (m + 1) + 1) * PiT n m := by
      unfold Pi PiT; rw [show m + 2 = m + 1 + 1 from rfl, prI_succ n 0 (m + 1) (by omega)]; ring
    have hM : M n (m + 3) (m + 2) = 1 := by unfold M; rw [show m + 2 + 1 = m + 3 by omega, prI_self]
    have hP : P n (m + 3) (m + 2 + 1) = n (m + 3) + 1 := by
      unfold P; rw [show m + 2 + 1 = m + 3 by omega, prI_succ n (m + 3) (m + 3) le_rfl, prI_self]; ring
    have hS : ∑ j ∈ Ico (m + 2 + 1) (m + 3), n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j) = 0 := by
      rw [show m + 2 + 1 = m + 3 by omega, Finset.Ico_self, Finset.sum_empty]
    unfold beta c
    rw [hM, hP, hS, hPi2]
    have : 0 ≤ n (m + 2) * n (m + 3) * (d n (m + 2) - 1) := mul_nonneg (mul_nonneg (h0 _) (h0 _)) (by linarith)
    nlinarith
  have hk : 0 < n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) := by have := h0 (m + 3); positivity
  have h1 := le_trans hβ hz
  have h6 : (6 : ℝ) ≤ n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) := by
    have : (3 : ℝ) ≤ n (m + 2) * (n (m + 3) + 2) := by nlinarith
    nlinarith
  refine ⟨h1, hk, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hk]; linarith
  · nlinarith
  · nlinarith [mul_nonneg (h0 (m + 2)) (h0 (m + 3))]

/-- **Lemma S89, the even-T identity**: Q_L(W) = ρ - α X' - γ Z' with X' = X_{L-3}, Z' = Z_{L-3}, z = W + 1,
ρ = z^2 - z c ((b + 1) a + 1) - a b c, α = (a + 1) c ((b + 1) z + b), γ = (a + 1)(z - c). -/
theorem S89_even_identity (hm : Even m) (W : ℝ) :
    let a := n (m + 1); let b := n (m + 2); let c := n (m + 3); let z := W + 1
    Q (betaMain n (m + 3)) (deltaMain n (m + 3)) W =
      (z ^ 2 - z * c * ((b + 1) * a + 1) - a * b * c) - (a + 1) * c * ((b + 1) * z + b) * XT n m -
        (a + 1) * (z - c) * ZT n m := by
  intro a b c z
  have hO : WSI n (oddW n) 0 (m + 1) = S0r n m := by rw [WSI_bot_zero n _ (m + 1) (by omega)]; simp [oddW, S0r]
  have hE : ZT n m = n 0 * Pim n m + S1r n m := by
    unfold ZT; rw [WSI_bot_zero n _ (m + 1) (by omega)]; simp [evenW, S1r, Pim, show Even 0 from ⟨0, rfl⟩]
  have hX : XT n m = (n 0 + 1) * Pim n m + S0r n m := by
    unfold XT PiT Pim; rw [prI_zero n (m + 1) (by omega), hO]
  have hQ : Q (betaMain n (m + 3)) (deltaMain n (m + 3)) W =
      (W + 1) ^ 2 - betaMain n (m + 3) * (W + 1) - (betaMain n (m + 3) - deltaMain n (m + 3)) := by unfold Q; ring
  rw [hQ, betaMain_sub_deltaMain m hm, betaMain_eq m hm, hX, hE, Pim_eq]
  simp only [a, b, c, z]; ring

end EL.Path

namespace EL.Path
open Finset

variable (n : ℕ → ℝ) (m : ℕ)

/-- the discriminant of a form with δ ≤ β and β > 0 is positive, and its largest root satisfies W* ≥ β - 1 -/
theorem disc_pos_and_root (β δ : ℝ) (hδ : δ ≤ β) (hβ : 0 < β) :
    0 < β ^ 2 + 4 * β - 4 * δ ∧ β - 1 ≤ Wstar β δ := by
  refine ⟨by nlinarith, ?_⟩
  unfold Wstar zstar
  have : |β| ≤ Real.sqrt (β ^ 2 + 4 * β - 4 * δ) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  rw [abs_of_pos hβ] at this; linarith

/-- **W* is a positive largest root** (both parities, T = m + 4 ≥ 4): W* ≥ β_{L-1} - 1 ≥ 11. -/
theorem WstarT_pos (hn : ∀ u, 1 ≤ n u) : 11 ≤ WstarT n (m + 4) := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  -- β_{L-1} ≥ 12 (from S89_all at W = W*), and W* ≥ W*_{L-1} ≥ β_{L-1} - 1
  have hS := S89_all n m hn (WstarT n (m + 4)) le_rfl
  have hP2 := (XZ_bounds n hn m).1
  have h6 : (6 : ℝ) ≤ n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) := by
    have ha := hn (m + 1); have hb := hn (m + 2); have hc := hn (m + 3)
    have : (3 : ℝ) ≤ n (m + 2) * (n (m + 3) + 2) := by nlinarith
    nlinarith
  nlinarith [hS.1, mul_nonneg (h0 (m + 2)) (h0 (m + 3))]

end EL.Path

namespace EL.Path

/-- **WBOUND at the cut t = L - 3** (both parities): W ≥ X' + 2 Z' + 2, from S89 (z ≥ 6 Π') and X + Z + 1 = 2Π,
X ≥ Π.  (Which tier the manuscript's WBOUND needs is not aligned here.) -/
theorem WBOUND_L3 (n : ℕ → ℝ) (m : ℕ) (hn : ∀ u, 1 ≤ n u) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    XT n m + 2 * ZT n m + 2 ≤ W := by
  have h6 := (S89_all n m hn W hW).2.2.2.2
  have hs := XZ_sum n m
  obtain ⟨hP, hPX, -⟩ := XZ_bounds n hn m
  linarith

end EL.Path
