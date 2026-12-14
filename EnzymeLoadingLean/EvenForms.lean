/-
  Phase 04: the last forms of an even-T path (Theorem 25, main text), literally, and their region identities at
  the cut L = m + 3 (m even, so T = L + 1 = m + 4 is even; T = 4 is m = 0).

  Paper (even T ≥ 4): h = n_L (n_{L-1} + 1) + 1, G = Σ_{even j ≤ L-3} n_j pr(j+1, L-2),
  e' = Σ_{odd j ≤ L-2} n_j pr(j+1, L-1), g' = Σ_{even j ≤ L-3} n_j pr(j+1, L-3), f' = 1 + Σ_{odd j ≤ L-4} n_j pr(j+1, L-3);
  main form    β_L = G h + n_L (2e' + n_{L-1} + 2),  δ_L = (n_{L-2} + 1)((2 n_L + 1) g' + 2 n_L f');
  extra form   e'' = n_1 pr(2, L-1) + Σ_{even j ∈ [2, L-1]} n_j pr(j+1, L-1),
               β_{L+1} = n_0 n_1 P_2 + n_L (2e'' + 1) + Σ_{odd j ∈ [3, L-2]} n_j P_{j+1},
               δ_{L+1} = (n_{L-1} + 1)(n_0 n_1 pr(2, L-2) + Σ_{odd j ∈ [3, L-2]} n_j pr(j+1, L-2)).
  Half-open indices: pr(a, b) = prI a (b + 1); "j ≤ L - 3" is j ∈ range (L - 2), etc.
-/
import EnzymeLoadingLean.RegionLink

namespace EL.Path
open Finset

variable (n : ℕ → ℝ) (L : ℕ)

def Ge : ℝ := ∑ j ∈ (range (L - 2)).filter Even, n j * prI n (j + 1) (L - 1)
def e1 : ℝ := ∑ j ∈ (range (L - 1)).filter Odd, n j * prI n (j + 1) L
def g1 : ℝ := ∑ j ∈ (range (L - 2)).filter Even, n j * prI n (j + 1) (L - 2)
def f1 : ℝ := 1 + ∑ j ∈ (range (L - 3)).filter Odd, n j * prI n (j + 1) (L - 2)
def hh : ℝ := n L * (n (L - 1) + 1) + 1
def betaMain : ℝ := Ge n L * hh n L + n L * (2 * e1 n L + n (L - 1) + 2)
def deltaMain : ℝ := (n (L - 2) + 1) * ((2 * n L + 1) * g1 n L + 2 * n L * f1 n L)
def e2 : ℝ := n 1 * prI n 2 L + ∑ j ∈ (Ico 2 L).filter Even, n j * prI n (j + 1) L
def betaExtra : ℝ := n 0 * n 1 * P n L 2 + n L * (2 * e2 n L + 1) + ∑ j ∈ (Ico 3 (L - 1)).filter Odd, n j * P n L (j + 1)
def deltaExtra : ℝ :=
  (n (L - 1) + 1) * (n 0 * n 1 * prI n 2 (L - 1) + ∑ j ∈ (Ico 3 (L - 1)).filter Odd, n j * prI n (j + 1) (L - 1))

/-- W* of an even-T path: the main and the additional last forms and the forms of tiers 0..L-1 -/
noncomputable def WstarEven : ℝ :=
  WstarL (betaMain n L, deltaMain n L)
    ((betaExtra n L, deltaExtra n L) :: (range L).toList.map (fun i => (beta n L i, delta n L i)))

/-- a sum over j < b with suffix products up to b + 1: factor out the top tier -/
theorem sum_top (f : ℕ → ℝ) (b : ℕ) :
    ∑ j ∈ range b, f j * prI n (j + 1) (b + 1) = (n b + 1) * ∑ j ∈ range b, f j * prI n (j + 1) b := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [prI_succ n (j + 1) b (by simp at hj; omega)]; ring

theorem filter_sum (p : ℕ → Prop) [DecidablePred p] (s : Finset ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ s.filter p, n j * g j = ∑ j ∈ s, (if p j then n j else 0) * g j := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun j _ => ?_); by_cases h : p j <;> simp [h]

theorem WSI_range (f : ℕ → ℝ) (b : ℕ) : ∑ j ∈ range b, f j * prI n (j + 1) b = WSI n f 0 b := by
  rw [Finset.range_eq_Ico]; rfl

section
variable {n}
variable (m : ℕ) (hm : Even m)
include hm

theorem oddW_eq_evenS : WSI n (oddW n) 0 (m + 1) = S0r n m := by
  rw [WSI_bot_zero n _ (m + 1) (by omega)]; simp [oddW, S0r]

theorem evenW_bot : WSI n (evenW n) 0 (m + 1) = n 0 * Pim n m + S1r n m := by
  rw [WSI_bot_zero n _ (m + 1) (by omega)]; simp [evenW, S1r, Pim, show Even 0 from ⟨0, rfl⟩]

theorem Ge_eq : Ge n (m + 3) = (n (m + 1) + 1) * (n 0 * Pim n m + S1r n m) := by
  unfold Ge
  rw [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 1 + 1 by omega, filter_sum, sum_top, WSI_range,
    ← evenW_bot m hm]; rfl

theorem e1_eq : e1 n (m + 3) = (n (m + 2) + 1) * ((n (m + 1) + 1) * S0r n m + n (m + 1)) := by
  unfold e1
  rw [show m + 3 - 1 = m + 2 by omega, filter_sum, show m + 3 = m + 2 + 1 by omega, sum_top, WSI_range]
  change (n (m + 2) + 1) * WSI n (oddW n) 0 (m + 2) = _
  rw [WSI_succ n _ 0 (m + 1) (by omega), oddW_eq_evenS m hm]
  have : Odd (m + 1) := hm.add_one
  simp [oddW, this]

theorem g1_eq : g1 n (m + 3) = n 0 * Pim n m + S1r n m := by
  unfold g1
  rw [show m + 3 - 2 = m + 1 by omega, filter_sum, WSI_range]; exact evenW_bot m hm

theorem f1_eq : f1 n (m + 3) = 1 + S0r n m := by
  unfold f1
  rw [show m + 3 - 3 = m by omega, show m + 3 - 2 = m + 1 by omega, filter_sum, ← oddW_eq_evenS m hm]
  unfold WSI
  rw [show Ico 0 (m + 1) = range (m + 1) by rw [Finset.range_eq_Ico], Finset.sum_range_succ]
  have : ¬ Odd m := Nat.not_odd_iff_even.2 hm
  simp [oddW, this]

theorem betaMain_eq : betaMain n (m + 3) =
    n (m + 3) * (n (m + 2) + 1) * ((n (m + 1) + 1) * ((n 0 + 1) * Pim n m + S0r n m) + n (m + 1)) +
      (n (m + 1) + 1) * (n 0 * Pim n m + S1r n m) + n (m + 3) := by
  unfold betaMain hh
  rw [Ge_eq m hm, e1_eq m hm, show m + 3 - 1 = m + 2 by omega, Pim_eq]; ring

theorem deltaMain_eq : deltaMain n (m + 3) =
    (n (m + 1) + 1) * ((2 * n (m + 3) + 1) * (n 0 * Pim n m + S1r n m) + 2 * n (m + 3) * (1 + S0r n m)) := by
  unfold deltaMain; rw [g1_eq m hm, f1_eq m hm, show m + 3 - 2 = m + 1 by omega]

/-- **S89, even T (the main last form identity of S89 / RISE2):** β_L - δ_L = Z c (b - 1) + 2 b c (X - Π) + b c, with
X = (a + 1) X' + a, Z = (a + 1) Z', Π = (a + 1) Π', X' = Π' + S0, Z' = n_0 Π + S1, Π' = (n_0 + 1) Π. -/
theorem betaMain_sub_deltaMain : betaMain n (m + 3) - deltaMain n (m + 3) =
    ((n (m + 1) + 1) * (n 0 * Pim n m + S1r n m)) * n (m + 3) * (n (m + 2) - 1) +
      2 * n (m + 2) * n (m + 3) * ((n (m + 1) + 1) * ((n 0 + 1) * Pim n m + S0r n m) + n (m + 1) -
        (n (m + 1) + 1) * ((n 0 + 1) * Pim n m)) + n (m + 2) * n (m + 3) := by
  rw [betaMain_eq m hm, deltaMain_eq m hm, Pim_eq]; ring

theorem deltaMain_le_betaMain (hn : ∀ u, 1 ≤ n u) : deltaMain n (m + 3) ≤ betaMain n (m + 3) := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hS0 : 0 ≤ S0r n m := WSI_nonneg n h0 _ (fun j => by unfold oddW; split_ifs <;> simp [h0 j]) _ _
  have hS1 : 0 ≤ S1r n m := WSI_nonneg n h0 _ (fun j => by unfold evenW; split_ifs <;> simp [h0 j]) _ _
  have hP : 0 ≤ Pim n m := le_of_lt (prI_pos n h0 _ _)
  have h := betaMain_sub_deltaMain m hm (n := n)
  have hb := hn (m + 2); have hc := h0 (m + 3); have ha := h0 (m + 1); have hn0 := h0 0
  have t1 : 0 ≤ ((n (m + 1) + 1) * (n 0 * Pim n m + S1r n m)) * n (m + 3) * (n (m + 2) - 1) := by
    apply mul_nonneg (mul_nonneg _ hc) (by linarith); positivity
  have t2 : 0 ≤ 2 * n (m + 2) * n (m + 3) * ((n (m + 1) + 1) * ((n 0 + 1) * Pim n m + S0r n m) + n (m + 1) -
      (n (m + 1) + 1) * ((n 0 + 1) * Pim n m)) := by
    apply mul_nonneg (by positivity); nlinarith
  have t3 : 0 ≤ n (m + 2) * n (m + 3) := mul_nonneg (h0 _) hc
  linarith

end

/-- **δ_{L+1} ≤ β_{L+1}** for the additional form (any L ≥ 3, sizes ≥ 1). -/
theorem deltaExtra_le_betaExtra (hn : ∀ u, 1 ≤ n u) (hL : 3 ≤ L) : deltaExtra n L ≤ betaExtra n L := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hP : ∀ j, j + 1 ≤ L - 1 → prI n (j + 1) (L - 1) * (n (L - 1) + 1) ≤ P n L (j + 1) := by
    intro j hj
    unfold P
    rw [show L + 1 = (L - 1) + 1 + 1 by omega, prI_succ n (j + 1) (L - 1 + 1) (by omega),
      prI_succ n (j + 1) (L - 1) hj, show L - 1 + 1 = L by omega]
    have := prI_ge_one n h0 (j + 1) (L - 1)
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ prI n (j + 1) (L - 1)) (by linarith [h0 (L - 1)] : (0:ℝ) ≤ n (L - 1) + 1)) (h0 L)]
  have he2 : 0 ≤ e2 n L := by
    unfold e2
    exact add_nonneg (mul_nonneg (h0 1) (le_of_lt (prI_pos n h0 _ _)))
      (Finset.sum_nonneg (fun j _ => mul_nonneg (h0 j) (le_of_lt (prI_pos n h0 _ _))))
  have h1 : n 0 * n 1 * prI n 2 (L - 1) * (n (L - 1) + 1) ≤ n 0 * n 1 * P n L 2 := by
    have := hP 1 (by omega); have := mul_nonneg (h0 0) (h0 1); nlinarith
  have h2 : (∑ j ∈ (Ico 3 (L - 1)).filter Odd, n j * prI n (j + 1) (L - 1)) * (n (L - 1) + 1) ≤
      ∑ j ∈ (Ico 3 (L - 1)).filter Odd, n j * P n L (j + 1) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum (fun j hj => ?_)
    have := hP j (by simp at hj; omega); nlinarith [h0 j]
  unfold deltaExtra betaExtra
  nlinarith [mul_nonneg (h0 L) (by linarith : (0:ℝ) ≤ 2 * e2 n L + 1)]

end EL.Path
