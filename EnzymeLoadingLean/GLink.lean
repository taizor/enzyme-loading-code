/-
  Phase 03: W ≥ W* on an actual odd-T path gives the region point with all coordinates ≥ 0 and all 11 constraints
  G of `forms` (S88Forms, cut parity todd = true) ≥ 0; connection to the certificate theorems of Phases 01-02.

  What remains a hypothesis after this file (for odd T): nothing about G or the region; the support-function bound
  h_{L-2}(-s_U) ≤ bnd (Lemma S68 claim, S64, DIAG) is NOT formalized, so (C1) of Theorem S88 is not claimed.
-/
import EnzymeLoadingLean.RegionLink
import EnzymeLoadingLean.S88UPart
import EnzymeLoadingLean.Batch.Coverage

namespace EL.S88
open Expr

/-! The pieces of `forms (1 + A) (1 + B) (1 + C) true`, named (definitionally equal to the `let`s of `forms`). -/
def faE : Expr := 1 + A
def fbE : Expr := 1 + B
def fcE : Expr := 1 + C
def n0E : Expr := 1 + N0
def PiE : Expr := 1 + S0 + S1
def PpE : Expr := (n0E + 1) * PiE
def ZpE : Expr := n0E * PiE + S1
def d1E : Expr := (faE + 1) * S0 + 1
def bL1E : Expr := fbE * ((faE + 1) * PpE * (fcE + 2) + fcE * d1E)
def dL1E : Expr := 2 * fbE * (faE + 1) * PpE
def d2E : Expr := S0 + 0
def bL2E : Expr := faE * ((PpE - d2E) * (fbE + 1) * (fcE + 2) + 2 * d2E * (fbE + 1) * (fcE + 1)) + fbE * (fcE + 1)
def b0E : Expr := n0E * PiE * (faE + 1) * (fbE + 1) * (fcE + 2) + (faE + 1) * (fbE + 1) * ((fcE + 1) * S0 + S1) +
  faE * (fbE + 1) + fbE * (fcE + 1)
def eE : Expr := (fbE + 1) * (faE + 1) * S0 + fbE
def bLE : Expr := (fcE + 1) * (fbE + 1) * ((faE + 1) * ZpE + faE) + fcE * (2 * eE + 1)
def bmdE : Expr := bLE - (fbE + 1) * ((faE + 1) * ZpE + faE)
def zE : Expr := bL1E + w

theorem formsG_true : formsG true =
    [zE * zE - bL1E * (zE + 1) + dL1E, zE * zE - bLE * zE - bmdE, zE - bL2E, w * (zE - bL2E), zE * (zE - bL2E),
      zE - b0E, w * (zE - b0E), zE * (zE - b0E), zE - bLE, w * (zE - bLE), zE * (zE - bLE)] := rfl

/-- the region point of uparts.py: (A, B, C, N0, S0, S1, w) = (a - 1, b - 1, c - 1, n0 - 1, s0, s1, w) -/
def rx (a b c n0 s0 s1 w : ℝ) : ℕ → ℝ
  | 0 => a - 1
  | 1 => b - 1
  | 2 => c - 1
  | 3 => n0 - 1
  | 4 => s0
  | 5 => s1
  | 6 => w
  | _ => 0

end EL.S88

namespace EL.Path
open EL EL.S88

variable (n : ℕ → ℝ) (m : ℕ)

/-- the region point of an odd-T path with tiers 0..m+3 at W -/
def regionPt (W : ℝ) : ℕ → ℝ :=
  rx (n (m + 1)) (n (m + 2)) (n (m + 3)) (n 0) (S0r n m) (S1r n m) (W + 1 - beta n (m + 3) (m + 2))

/-- **W ≥ W*** gives, for every tier i ≤ L - 1 and for the last form: Q ≥ 0 and W + 1 ≥ β (odd T, sizes ≥ 1). -/
theorem wstar_bounds (hn : ∀ u, 1 ≤ n u) (W : ℝ) (hW : WstarOdd n (m + 3) ≤ W) :
    (∀ i < m + 3, beta n (m + 3) i ≤ W + 1 ∧ 0 ≤ Q (beta n (m + 3) i) (delta n (m + 3) i) W) ∧
      betaLast n (m + 3) ≤ W + 1 ∧ 0 ≤ Q (betaLast n (m + 3)) (deltaLast n (m + 3)) W := by
  have hle := le_WstarL (betaLast n (m + 3), deltaLast n (m + 3))
    ((Finset.range (m + 3)).toList.map (fun i => (beta n (m + 3) i, delta n (m + 3) i)))
  have hW' : WstarL (betaLast n (m + 3), deltaLast n (m + 3))
      ((Finset.range (m + 3)).toList.map (fun i => (beta n (m + 3) i, delta n (m + 3) i))) ≤ W := hW
  refine ⟨fun i hi => ?_, ?_⟩
  · have h1 := hle (beta n (m + 3) i, delta n (m + 3) i)
      (List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_range.2 hi), rfl⟩))
    have h2 : Wstar (beta n (m + 3) i) (delta n (m + 3) i) ≤ W := le_trans h1 hW'
    exact ⟨z_ge_beta_of_ge _ _ _ (delta_le_beta n (m + 3) hn i hi) h2, Q_nonneg_of_ge _ _ _ h2⟩
  · have h2 : Wstar (betaLast n (m + 3)) (deltaLast n (m + 3)) ≤ W :=
      le_trans (hle (betaLast n (m + 3), deltaLast n (m + 3)) List.mem_cons_self) hW'
    exact ⟨z_ge_beta_of_ge _ _ _ (deltaLast_le_betaLast n (m + 3) hn (by omega)) h2, Q_nonneg_of_ge _ _ _ h2⟩

/-- **Region and G.**  On an odd-T path (tiers 0..m+3, m odd) with sizes ≥ 1 and W ≥ W*, every coordinate of the
region point is ≥ 0 and every constraint G of `forms` (cut parity todd = true) is ≥ 0. -/
theorem region_and_G (hn : ∀ u, 1 ≤ n u) (hm : Odd m) (W : ℝ) (hW : WstarOdd n (m + 3) ≤ W) :
    (∀ i, 0 ≤ regionPt n m W i) ∧ ∀ g ∈ formsG true, 0 ≤ g.eval (regionPt n m W) := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  obtain ⟨hi, hzL, hQL⟩ := wstar_bounds n m hn W hW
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
  -- the values of the named pieces at the region point
  set x := regionPt n m W
  have eA : (1 + A).eval x = n (m + 1) := by simp [x, regionPt, rx, A]
  have eB : (1 + B).eval x = n (m + 2) := by simp [x, regionPt, rx, B]
  have eC : (1 + C).eval x = n (m + 3) := by simp [x, regionPt, rx, C]
  have eN : (1 + N0).eval x = n 0 := by simp [x, regionPt, rx, N0]
  have eS0 : S0.eval x = S0r n m := by simp [x, regionPt, rx, S0]
  have eS1 : S1.eval x = S1r n m := by simp [x, regionPt, rx, S1]
  have ew : w.eval x = W + 1 - beta n (m + 3) (m + 2) := by simp [x, regionPt, rx, w]
  have eL1 : bL1E.eval x = beta n (m + 3) (m + 2) := by
    rw [betaL1_eq m hm, hPim]
    simp only [bL1E, fbE, faE, fcE, PpE, n0E, PiE, d1E, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, eA, eB, eC, eN,
      eS0, eS1, Nat.cast_one, Nat.cast_ofNat] <;> ring
  have edL1 : dL1E.eval x = delta n (m + 3) (m + 2) := by
    rw [deltaL1_eq m hm, hPim]
    simp only [dL1E, fbE, faE, PpE, n0E, PiE, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, eA, eB, eN, eS0, eS1,
      Nat.cast_one, Nat.cast_ofNat] <;> ring
  have eL2 : bL2E.eval x = beta n (m + 3) (m + 1) := by
    rw [betaL2_eq m hm, hPim]
    simp only [bL2E, fbE, faE, fcE, PpE, n0E, PiE, d2E, Expr.eval_add', Expr.eval_mul', Expr.eval_sub', Expr.eval_ofNat,
      eA, eB, eC, eN, eS0, eS1, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero] <;> ring
  have e0 : b0E.eval x = beta n (m + 3) 0 := by
    rw [beta0_eq m hm, hPim]
    simp only [b0E, fbE, faE, fcE, n0E, PiE, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, eA, eB, eC, eN, eS0, eS1,
      Nat.cast_one, Nat.cast_ofNat] <;> ring
  have eL : bLE.eval x = betaLast n (m + 3) := by
    rw [betaLast_eq m hm, hPim]
    simp only [bLE, eE, fbE, faE, fcE, ZpE, n0E, PiE, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, eA, eB, eC, eN,
      eS0, eS1, Nat.cast_one, Nat.cast_ofNat] <;> ring
  have ebmd : bmdE.eval x = betaLast n (m + 3) - deltaLast n (m + 3) := by
    rw [deltaLast_eq m hm, hPim]
    simp only [bmdE, Expr.eval_sub', eL, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, fbE, faE, ZpE, n0E, PiE, eA, eB,
      eN, eS0, eS1, Nat.cast_one] <;> ring
  have ez : zE.eval x = W + 1 := by simp only [zE, Expr.eval_add', eL1, ew]; ring
  have hz0' : 0 ≤ W + 1 := by linarith
  have hw : 0 ≤ W + 1 - beta n (m + 3) (m + 2) := by linarith
  rw [formsG_true]
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  have q1 : Q (beta n (m + 3) (m + 2)) (delta n (m + 3) (m + 2)) W =
      (W + 1) * (W + 1) - beta n (m + 3) (m + 2) * (W + 1 + 1) + delta n (m + 3) (m + 2) := by unfold Q; ring
  have qL : Q (betaLast n (m + 3)) (deltaLast n (m + 3)) W =
      (W + 1) * (W + 1) - betaLast n (m + 3) * (W + 1) - (betaLast n (m + 3) - deltaLast n (m + 3)) := by unfold Q; ring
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

/-- **Analytic connection for U001 (Phase 01 U part), odd T.**  On every odd-T path with sizes ≥ 1 and every
W ≥ W*, some piece contains the region point and its certified inequality s_f - bnd ≥ 0 holds there.  No
hypothesis on G or on the region remains; the support-function bound h ≤ bnd is not part of this statement. -/
theorem U001_odd_path (hn : ∀ u, 1 ≤ n u) (hm : Odd m) (W : ℝ) (hW : WstarOdd n (m + 3) ≤ W) :
    ∃ k < 8, (∀ g ∈ (stmt uKey true k).2, 0 ≤ g.eval (regionPt n m W)) ∧
      0 ≤ (stmt uKey true k).1.eval (regionPt n m W) := by
  obtain ⟨hx, hG⟩ := region_and_G n m hn hm W hW
  exact C1_covered uKey true (fun k hk x hx hB => upart_C1 true k hk x hx hB) _ hx hG

/-- the same for every certified entry of the Phase 02 batch (44 U parts) -/
theorem batch_odd_path (hn : ∀ u, 1 ≤ n u) (hm : Odd m) (W : ℝ) (hW : WstarOdd n (m + 3) ≤ W) :
    ∀ e ∈ EL.S88.Batch.allEntries, ∃ k < 8, (∀ g ∈ (stmt (uOf e.d) true k).2, 0 ≤ g.eval (regionPt n m W)) ∧
      0 ≤ (stmt (uOf e.d) true k).1.eval (regionPt n m W) := by
  intro e he
  obtain ⟨hx, hG⟩ := region_and_G n m hn hm W hW
  exact C1_covered (uOf e.d) true (fun k hk x hx hB => EL.S88.Batch.batch_C1 e he true k hk x hx hB) _ hx hG

end EL.Path

namespace EL.Path
variable (n : ℕ → ℝ) (m : ℕ)

/-- **Lemma S89, first part (odd T).**  With κ = b (c + 2), z = W + 1 ≥ κ (a + 1) Π' + b c and z ≥ 6 Π', where
a = n_{L-2}, b = n_{L-1}, c = n_L and Π' = pr(0, L - 3).  (The even-T identity of S89 is not formalized.) -/
theorem S89_odd (hn : ∀ u, 1 ≤ n u) (hm : Odd m) (W : ℝ) (hW : WstarOdd n (m + 3) ≤ W) :
    n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) * prI n 0 (m + 1) + n (m + 2) * n (m + 3) ≤ W + 1 ∧
      6 * prI n 0 (m + 1) ≤ W + 1 := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  obtain ⟨hi, -⟩ := wstar_bounds n m hn W hW
  have hz := (hi (m + 2) (by omega)).1
  rw [betaL1_eq m hm] at hz
  have hPp : prI n 0 (m + 1) = (n 0 + 1) * Pim n m := prI_zero n (m + 1) (by omega)
  have hS0 : 0 ≤ S0r n m := WSI_nonneg n h0 _ (fun j => by unfold oddW; split_ifs <;> simp [h0 j]) _ _
  have hP1 := prI_ge_one n h0 0 (m + 1)
  have ha := hn (m + 1); have hb := hn (m + 2); have hc := hn (m + 3)
  rw [← hPp] at hz
  have key : 0 ≤ n (m + 2) * n (m + 3) * ((n (m + 1) + 1) * S0r n m) := by
    have := h0 (m + 2); have := h0 (m + 3); positivity
  have first : n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) * prI n 0 (m + 1) + n (m + 2) * n (m + 3) ≤ W + 1 := by
    refine le_trans ?_ hz
    nlinarith [key]
  refine ⟨first, le_trans ?_ first⟩
  have h6 : (6 : ℝ) ≤ n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) := by
    have h1 : (3 : ℝ) ≤ n (m + 3) + 2 := by linarith
    have h2 : (2 : ℝ) ≤ n (m + 1) + 1 := by linarith
    have h3 : (3 : ℝ) ≤ n (m + 2) * (n (m + 3) + 2) := by nlinarith
    nlinarith
  have hbc : 0 ≤ n (m + 2) * n (m + 3) := mul_nonneg (h0 _) (h0 _)
  nlinarith [mul_le_mul_of_nonneg_right h6 (by linarith : (0:ℝ) ≤ prI n 0 (m + 1))]

end EL.Path
