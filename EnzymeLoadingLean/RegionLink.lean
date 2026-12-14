/-
  Phase 03: from an actual path and W ≥ W* to the region point and to G ≥ 0 (odd T; cut parity todd = true).

  The path has tiers 0..L with L = m + 3 (T = L + 1 tiers; the cut T' = L - 3 = m of review/lib/uparts.py), odd T
  (m odd).  Region values (uparts.py): A = n_{L-2} - 1, B = n_{L-1} - 1, C = n_L - 1, N0 = n_0 - 1,
  S0 = Σ_{odd j ∈ [1, m]} n_j pr(j+1, m), S1 = Σ_{even j ∈ [1, m]} n_j pr(j+1, m), w = W + 1 - β_{L-1}.
  Proved here: every region value ≥ 0 and every one of the 11 constraints G of `forms` (S88Forms) ≥ 0, from the
  definitions of Theorem 25 and W ≥ W* (all forms of the path).  Even T (todd = false) is not covered in this phase.
-/
import EnzymeLoadingLean.Theorem25Forms
import EnzymeLoadingLean.S88Cover

namespace EL.Path
open Finset

variable (n : ℕ → ℝ) (m : ℕ)

def oddW (j : ℕ) : ℝ := if Odd j then n j else 0
def evenW (j : ℕ) : ℝ := if Even j then n j else 0

/-- S0, S1 and Π of the middle tiers 1..m -/
def S0r : ℝ := WSI n (oddW n) 1 (m + 1)
def S1r : ℝ := WSI n (evenW n) 1 (m + 1)
def Pim : ℝ := prI n 1 (m + 1)

theorem split_parity (j : ℕ) : n j = oddW n j + evenW n j := by
  unfold oddW evenW
  rcases Nat.even_or_odd j with h | h
  · simp [h, Nat.not_odd_iff_even.2 h]
  · simp [h, Nat.not_even_iff_odd.2 h]

theorem Pim_eq : Pim n m = 1 + S0r n m + S1r n m := by
  have h : WSI n n 1 (m + 1) = WSI n (oddW n) 1 (m + 1) + WSI n (evenW n) 1 (m + 1) := by
    rw [← WSI_add]; congr 1; funext j; exact split_parity n j
  unfold Pim S0r S1r
  rw [prI_telescope n 1 (m + 1) (by omega), h]; ring

theorem prI_zero (b : ℕ) (hb : 0 < b) : prI n 0 b = (n 0 + 1) * prI n 1 b := by
  unfold prI; rw [Finset.prod_eq_prod_Ico_succ_bot hb]

/-- d_{m+1} = S0 + [m even] (the alternating sum d against the odd weighted sum) -/
theorem d_eq (m : ℕ) : d n (m + 1) = WSI n (oddW n) 1 (m + 1) + (if Even m then 1 else 0) := by
  induction m with
  | zero => simp [d, WSI_empty]
  | succ k ih =>
    rw [show d n (k + 1 + 1) = (n (k + 1) + 1) * d n (k + 1) + (-1) ^ (k + 1) from rfl, ih,
      WSI_succ n _ 1 (k + 1) (by omega)]
    unfold oddW
    rcases Nat.even_or_odd k with h | h
    · have h1 : Odd (k + 1) := h.add_one
      have h2 : ¬ Even (k + 1) := Nat.not_even_iff_odd.2 h1
      simp [h, h1, h2, pow_succ, h.neg_one_pow]; ring
    · have h1 : Even (k + 1) := h.add_one
      have h2 : ¬ Odd (k + 1) := Nat.not_odd_iff_even.2 h1
      simp [Nat.not_even_iff_odd.2 h, h1, h2, h1.neg_one_pow]

/-- a parity-filtered sum over range b as a weighted suffix sum -/
theorem sum_filter_eq_WSI (p : ℕ → Prop) [DecidablePred p] (b : ℕ) :
    ∑ j ∈ (range b).filter p, n j * prI n (j + 1) b = WSI n (fun j => if p j then n j else 0) 0 b := by
  rw [Finset.sum_filter, Finset.range_eq_Ico]; unfold WSI
  refine Finset.sum_congr rfl (fun j _ => ?_); by_cases h : p j <;> simp [h]

theorem WSI_bot_zero (f : ℕ → ℝ) (b : ℕ) (hb : 0 < b) : WSI n f 0 b = f 0 * prI n 1 b + WSI n f 1 b := by
  unfold WSI; rw [Finset.sum_eq_sum_Ico_succ_bot hb]

/-! ## The β, δ of the forms used by S88, in region terms (odd T, i.e. m odd) -/

section
variable {n}
variable (hm : Odd m)
include hm

theorem dL1_eq : d n (m + 2) = (n (m + 1) + 1) * S0r n m + 1 := by
  rw [show d n (m + 2) = (n (m + 1) + 1) * d n (m + 1) + (-1) ^ (m + 1) from rfl, d_eq,
    (hm.add_one).neg_one_pow]
  simp [S0r, Nat.not_even_iff_odd.2 hm]

theorem betaL1_eq : beta n (m + 3) (m + 2) =
    n (m + 2) * ((n 0 + 1) * Pim n m * (n (m + 1) + 1) * (n (m + 3) + 2) +
      n (m + 3) * ((n (m + 1) + 1) * S0r n m + 1)) := by
  have hPi : Pi n (m + 2) = (n 0 + 1) * Pim n m * (n (m + 1) + 1) := by
    unfold Pi Pim; rw [prI_succ n 0 (m + 1) (by omega), prI_zero n (m + 1) (by omega)]
  have hc : c n (m + 2) = (n 0 + 1) * Pim n m * (n (m + 1) + 1) - ((n (m + 1) + 1) * S0r n m + 1) := by
    unfold c; rw [hPi, dL1_eq m hm]
  have hM : M n (m + 3) (m + 2) = 1 := by unfold M; rw [show m + 2 + 1 = m + 3 by omega, prI_self]
  have hP : P n (m + 3) (m + 2 + 1) = n (m + 3) + 1 := by
    unfold P; rw [show m + 2 + 1 = m + 3 by omega, prI_succ n (m + 3) (m + 3) le_rfl, prI_self] <;> ring
  have hS : ∑ j ∈ Ico (m + 2 + 1) (m + 3), n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j) = 0 := by
    rw [show m + 2 + 1 = m + 3 by omega, Finset.Ico_self, Finset.sum_empty]
  unfold beta
  rw [hc, hM, hP, hS, dL1_eq m hm]; ring

theorem deltaL1_eq : delta n (m + 3) (m + 2) = 2 * n (m + 2) * (n (m + 1) + 1) * ((n 0 + 1) * Pim n m) := by
  unfold delta M Pi Pim
  rw [prI_succ n 0 (m + 1) (by omega), prI_zero n (m + 1) (by omega), prI_self] <;> ring

theorem betaL2_eq : beta n (m + 3) (m + 1) =
    n (m + 1) * (((n 0 + 1) * Pim n m - S0r n m) * (n (m + 2) + 1) * (n (m + 3) + 2) +
      2 * S0r n m * (n (m + 2) + 1) * (n (m + 3) + 1)) + n (m + 2) * (n (m + 3) + 1) := by
  have hd : d n (m + 1) = S0r n m := by rw [d_eq]; simp [S0r, Nat.not_even_iff_odd.2 hm]
  have hc : c n (m + 1) = (n 0 + 1) * Pim n m - S0r n m := by
    unfold c Pi Pim; rw [prI_zero n (m + 1) (by omega), hd]
  have hM : M n (m + 3) (m + 1) = n (m + 2) + 1 := by
    unfold M; rw [show m + 1 + 1 = m + 2 by omega, show m + 3 = m + 2 + 1 by omega,
      prI_succ n (m + 2) (m + 2) le_rfl, prI_self] <;> ring
  have hP : P n (m + 3) (m + 1 + 1) = (n (m + 2) + 1) * (n (m + 3) + 1) := by
    unfold P; rw [show m + 1 + 1 = m + 2 by omega, show m + 3 + 1 = m + 2 + 1 + 1 by omega,
      prI_succ n (m + 2) (m + 2 + 1) (by omega), prI_succ n (m + 2) (m + 2) le_rfl, prI_self] <;> ring
  have hS : ∑ j ∈ Ico (m + 1 + 1) (m + 3), n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j) =
      n (m + 2) * (n (m + 3) + 1) := by
    rw [show m + 1 + 1 = m + 2 by omega, show Ico (m + 2) (m + 3) = {m + 2} by ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega,
      Finset.sum_singleton, if_pos (by omega)]
    unfold P; rw [show m + 2 + 1 = m + 3 by omega, prI_succ n (m + 3) (m + 3) le_rfl, prI_self] <;> ring
  unfold beta
  rw [hc, hd, hM, hP, hS]; ring

/-- the weight of the sum in β_0, with the parity of L - 1 = m + 2 -/
theorem beta0_sum : (∑ j ∈ Ico 1 (m + 3), n j *
      (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j)) =
    (n (m + 2) + 1) * ((n (m + 1) + 1) * ((n (m + 3) + 1) * S0r n m + S1r n m) + n (m + 1)) +
      n (m + 2) * (n (m + 3) + 1) := by
  set f : ℕ → ℝ := fun j => (n (m + 3) + 1) * oddW n j + evenW n j
  have hf : ∀ j ∈ Ico 1 (m + 3), n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j) =
      (n j * (if j % 2 = 1 then n (m + 3) + 1 else 1)) * prI n (j + 1) (m + 3) := by
    intro j hj
    have hj3 : j + 1 ≤ m + 3 := by simp at hj; omega
    have hpar : (m + 3 - 1) % 2 = 1 := by obtain ⟨k, rfl⟩ := hm; omega
    rw [hpar]; split_ifs
    · rw [P_eq n _ _ hj3]; ring
    · simp [M]
  rw [Finset.sum_congr rfl hf]
  change WSI n (fun j => n j * (if j % 2 = 1 then n (m + 3) + 1 else 1)) 1 (m + 3) = _
  rw [show m + 3 = (m + 2) + 1 by omega, WSI_succ n _ 1 (m + 2) (by omega), WSI_succ n _ 1 (m + 1) (by omega)]
  have hfe : (fun j => n j * (if j % 2 = 1 then n (m + 3) + 1 else 1)) = fun j => (n (m + 3) + 1) * oddW n j + evenW n j := by
    funext j; unfold oddW evenW
    rcases Nat.even_or_odd j with h | h
    · simp [h, Nat.not_odd_iff_even.2 h, Nat.even_iff.1 h]
    · simp [h, Nat.not_even_iff_odd.2 h, Nat.odd_iff.1 h]; ring
  rw [hfe, WSI_add, WSI_smul]
  have h1 : (m + 1) % 2 = 0 := by obtain ⟨k, rfl⟩ := hm; omega
  have h2 : (m + 2) % 2 = 1 := by obtain ⟨k, rfl⟩ := hm; omega
  simp [h1, h2, S0r, S1r] <;> ring

theorem beta0_eq : beta n (m + 3) 0 =
    n 0 * Pim n m * (n (m + 1) + 1) * (n (m + 2) + 1) * (n (m + 3) + 2) +
      (n (m + 1) + 1) * (n (m + 2) + 1) * ((n (m + 3) + 1) * S0r n m + S1r n m) +
      n (m + 1) * (n (m + 2) + 1) + n (m + 2) * (n (m + 3) + 1) := by
  have hM : M n (m + 3) 0 = Pim n m * (n (m + 1) + 1) * (n (m + 2) + 1) := by
    unfold M Pim; rw [show (0 : ℕ) + 1 = 1 from rfl, show m + 3 = (m + 2) + 1 by omega,
      prI_succ n 1 (m + 2) (by omega), prI_succ n 1 (m + 1) (by omega)]
  have hc0 : c n 0 = 1 := by simp [c, d, Pi, prI_self]
  unfold beta
  rw [show (0 : ℕ) + 1 = 1 from rfl, beta0_sum m hm, hM, hc0]
  simp [d] <;> ring

theorem gL_eq : gL n (m + 3) = (n (m + 1) + 1) * (n 0 * Pim n m + S1r n m) + n (m + 1) := by
  unfold gL
  rw [show m + 3 - 1 = m + 2 by omega, sum_filter_eq_WSI]
  change WSI n (evenW n) 0 (m + 2) = _
  rw [WSI_succ n _ 0 (m + 1) (by omega), WSI_bot_zero n _ (m + 1) (by omega)]
  have h1 : Even (m + 1) := hm.add_one
  simp [evenW, h1, S1r, Pim] <;> ring

theorem eL_eq : eL n (m + 3) = (n (m + 2) + 1) * (n (m + 1) + 1) * S0r n m + n (m + 2) := by
  unfold eL
  rw [sum_filter_eq_WSI]
  change WSI n (oddW n) 0 (m + 3) = _
  rw [show m + 3 = (m + 2) + 1 by omega, WSI_succ n _ 0 (m + 2) (by omega), WSI_succ n _ 0 (m + 1) (by omega),
    WSI_bot_zero n _ (m + 1) (by omega)]
  have h1 : ¬ Odd (m + 1) := Nat.not_odd_iff_even.2 hm.add_one
  have h2 : Odd (m + 2) := by obtain ⟨k, rfl⟩ := hm; exact ⟨k + 1, by ring⟩
  simp [oddW, h1, h2, S0r] <;> ring

theorem lastSum_eq : n 0 * P n (m + 3) 1 + ∑ j ∈ (Ico 2 (m + 3 - 1)).filter Even, n j * P n (m + 3) (j + 1) =
    (n (m + 3) + 1) * ((n (m + 2) + 1) * ((n (m + 1) + 1) * (n 0 * Pim n m + S1r n m) + n (m + 1))) := by
  have h2 : ¬ Even (m + 2) := by obtain ⟨k, rfl⟩ := hm; exact Nat.not_even_iff_odd.2 ⟨k + 1, by ring⟩
  have hW : WSI n (evenW n) 0 (m + 3) =
      (n (m + 2) + 1) * ((n (m + 1) + 1) * (n 0 * Pim n m + S1r n m) + n (m + 1)) := by
    rw [show m + 3 = (m + 2) + 1 by omega, WSI_succ n _ 0 (m + 2) (by omega), WSI_succ n _ 0 (m + 1) (by omega),
      WSI_bot_zero n _ (m + 1) (by omega)]
    have h1 : Even (m + 1) := hm.add_one
    simp [evenW, h1, h2, S1r, Pim]
  -- WSI evenW 0 (m+3) = n_0 prI 1 (m+3) + Σ_{even j ∈ [2, m+1]} n_j prI (j+1) (m+3)
  have hsplit : WSI n (evenW n) 0 (m + 3) =
      n 0 * prI n 1 (m + 3) + ∑ j ∈ (Ico 2 (m + 2)).filter Even, n j * prI n (j + 1) (m + 3) := by
    unfold WSI
    rw [← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 1 ≤ m + 3),
      ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ m + 3),
      ← Finset.sum_Ico_consecutive _ (by omega : 2 ≤ m + 2) (by omega : m + 2 ≤ m + 3),
      Nat.Ico_succ_singleton, show (2 : ℕ) = 1 + 1 from rfl, Nat.Ico_succ_singleton,
      show m + 3 = (m + 2) + 1 by omega, Nat.Ico_succ_singleton, Finset.sum_filter]
    simp only [Finset.sum_singleton, evenW, h2, show ¬ Even 1 by decide, show Even 0 from ⟨0, rfl⟩, if_true,
      if_false, zero_mul, add_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_); split_ifs <;> simp
  have hA : ∑ j ∈ (Ico 2 (m + 3 - 1)).filter Even, n j * P n (m + 3) (j + 1) =
      (n (m + 3) + 1) * ∑ j ∈ (Ico 2 (m + 2)).filter Even, n j * prI n (j + 1) (m + 3) := by
    rw [show m + 3 - 1 = m + 2 by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [P_eq n _ _ (by simp at hj; omega)]; ring
  rw [hA, P_eq n _ 1 (by omega), ← hW, hsplit]; ring

theorem betaLast_eq : betaLast n (m + 3) =
    (n (m + 3) + 1) * (n (m + 2) + 1) * ((n (m + 1) + 1) * (n 0 * Pim n m + S1r n m) + n (m + 1)) +
      n (m + 3) * (2 * ((n (m + 2) + 1) * (n (m + 1) + 1) * S0r n m + n (m + 2)) + 1) := by
  have := lastSum_eq (n := n) m hm
  unfold betaLast
  rw [eL_eq m hm]; linarith

theorem deltaLast_eq : deltaLast n (m + 3) =
    (n (m + 2) + 1) * ((n (m + 1) + 1) * (n 0 * Pim n m + S1r n m) + n (m + 1)) := by
  unfold deltaLast; rw [gL_eq m hm, show m + 3 - 1 = m + 2 by omega]

end

end EL.Path
