/-
  Phase 24: Proposition S150 for open-start paths of three tiers, by the Kronecker test.

  By Proposition S60 the piece on tiers a, a + 1, a + 2 has W ≥ W*(n_{a−1}, n_a, n_{a+1}, n_{a+2}) ≥ β_0 − 1, and β_0
  is smallest at n_{a−1} = 1: B = (n_0 + 1)(n_1 + 1)(n_2 + 2) + n_0 (n_1 + 1) + n_1 (n_2 + 1) − 1 for the piece's own
  sizes (`B3O_le`).  Only the 18 + 42 extreme start rows are tested (`ShortRow`); every triple passes with this one
  bound.
-/
import EnzymeLoadingLean.ShortRow

set_option Elab.async false

namespace EL.Short
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen EL.S58 EL.Kron EL.Path

/-- B = 15 + 8 a_0 + 9 a_1 + 5 a_2 + 4 a_0 a_1 + 2 a_0 a_2 + 3 a_1 a_2 + a_0 a_1 a_2 -/
def BO : Poly := [(15, []), (8, [1]), (9, [0, 1]), (4, [1, 1]), (5, [0, 0, 1]), (2, [1, 0, 1]), (3, [0, 1, 1]),
  (1, [1, 1, 1])]

theorem linBO : linB BO = true := by decide

theorem BO_eval (n : ℕ → ℝ) : Poly.eval (fun i => n i - 1) BO =
    (n 0 + 1) * ((n 1 + 1) * (n 2 + 2)) + n 0 * (n 1 + 1) + n 1 * (n 2 + 1) - 1 := by
  simp [BO, Poly.eval, monoEval]; ring

theorem beta4_0 (m : ℕ → ℝ) : beta m 3 0 = m 0 * ((m 1 + 1) * (m 2 + 1) * (m 3 + 2)) + m 1 * (m 2 + 1) + m 2 * (m 3 + 1) := by
  simp [beta, c, d, M, P, Pi, prI, Finset.prod_Ico_succ_top, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
  ring

/-- the bound of an open three-tier piece from the threshold of the path extended by one tier in front -/
theorem B3O_le (m : ℕ → ℝ) (hm : ∀ u, 1 ≤ m u) (W : ℝ) (hW : WstarT m 4 ≤ W) :
    (m 1 + 1) * ((m 2 + 1) * (m 3 + 2)) + m 1 * (m 2 + 1) + m 2 * (m 3 + 1) - 1 ≤ W := by
  have hW' : WstarEven m 3 ≤ W := by
    unfold WstarT at hW; rw [if_neg (by decide)] at hW; simpa using hW
  have hle := le_WstarL (betaMain m 3, deltaMain m 3)
    ((betaExtra m 3, deltaExtra m 3) :: (Finset.range 3).toList.map (fun i => (beta m 3 i, delta m 3 i)))
  have h := hle (beta m 3 0, delta m 3 0)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨0, by simp, rfl⟩)))
  have hb := z_ge_beta_of_ge _ _ W (delta_le_beta m 3 hm 0 (by norm_num)) (le_trans h hW')
  rw [beta4_0] at hb
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
  have : 0 ≤ (m 0 - 1) * ((m 1 + 1) * (m 2 + 1) * (m 3 + 2)) := by
    have : 0 ≤ m 0 - 1 := by linarith
    positivity
  nlinarith

/-! ## the test of an open triple -/

theorem entBO : entOK 1 (yB BO) 128000 = true ∧ entOK 2 (yB BO) 123000 = true := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

def ok3O (g0 g1 g2 l1 l2 : Nat) : Bool := kronOK 10 64 (evZ (ptK (WXof BO)) (tr3 1 0 g0 g1 g2 l1 l2))

def rowO (g0 l1 l2 : Nat) : Bool :=
  let WX := WXof BO
  let sZ := (sL 1 0 g0 l1).map (evalZ (ptK WX 0))
  (shiftG 1 ((l2 : Int) - l1)).all (fun g1 =>
    let vZ := (mC g1 l1 l2).map (fun mj => (List.zipWith (· * ·) sZ (mj.map (evalZ (ptK WX 1)))).sum)
    (shiftG 2 (3 - (l2 : Int))).all (fun g2 =>
      kronOK 10 64 (List.zipWith (· * ·) vZ ((rL g2 l2).map (evalZ (ptK WX 2)))).sum))

theorem rowO_sound (g0 l1 l2 : Nat) (h : rowO g0 l1 l2 = true) :
    ∀ g1 ∈ shiftG 1 ((l2 : Int) - l1), ∀ g2 ∈ shiftG 2 (3 - (l2 : Int)), ok3O g0 g1 g2 l1 l2 = true := by
  intro g1 hg1 g2 hg2
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h g1 hg1) g2 hg2
  simp only [ok3O]; rw [tr3, evZ_tree3]; exact h1

theorem ok3O_sound (g0 g1 g2 l1 l2 : Nat) (hg0 : g0 ∈ gensOf 1) (hg1 : g1 ∈ gensOf 1) (hg2 : g2 ∈ gensOf 2)
    (hok : ok3O g0 g1 g2 l1 l2 = true) (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ)
    (hW : (n 0 + 1) * ((n 1 + 1) * (n 2 + 2)) + n 0 * (n 1 + 1) + n 1 * (n 2 + 1) - 1 ≤ W) :
    0 ≤ (mat (letterOf 1 g0) (n 0) W * Pr l1 * mat (letterOf 1 g1) (n 1) W * Pr l2 * mat (letterOf 2 g2) (n 2) W)
      0 19 := by
  have hv : (mat (letterOf 1 g0) (n 0) W * Pr l1 * mat (letterOf 1 g1) (n 1) W * Pr l2 * mat (letterOf 2 g2) (n 2) W)
      0 19 = evR (fun t => xs (n (t % 3)) W) (tr3 1 0 g0 g1 g2 l1 l2) := by
    rw [tr3, evR_tree3_xs]; exact gen3_val 1 g0 g1 g2 l1 l2 0 _ _ _ _
  have hbd := tree3_bounds BO 1 0 g0 g1 g2 l1 l2 128000 128000 123000 entBO.1 entBO.1 entBO.2 hg0 hg1 hg2
  rw [hv]
  exact kron_at BO linBO _ (by simp only [tr3]; have := hbd.1; omega) (by simp only [tr3]; have := hbd.2; omega) hok n hn W
    (by rw [BO_eval]; exact hW)

end EL.Short
