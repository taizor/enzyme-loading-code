/-
  Phase 12 (vertex classes, semantics 1): the stop-tier variables of region D and the forms of Theorem 25 in them.

  For 1 ≤ τ ≤ m (T = m, tiers 0..m+3, L = m + 3):
    Ppre = pr(1, τ − 1) = 1 + R0 + R1,  R0 = Σ_{odd j < τ}, R1 = Σ_{even 1 ≤ j < τ}   (`Ppre_eq`)
    Λ = pr(τ + 1, m) = 1 + E1 + E2,  E1 = Σ_{τ < j ≤ m, j ≡ m}, E2 = Σ_{τ < j ≤ m, j ≢ m}   (`Lam_eq`)
    Π_{1..m} = Ppre (ν + 1) Λ,  S₀ = R0 (ν + 1) Λ + [τ odd] ν Λ + E_odd,  S₁ = R1 (ν + 1) Λ + [τ even] ν Λ + E_even
  and β_τ, δ_τ (`beta_tau`, `delta_tau`), the extra last form of even T in the slice τ = 1 (`betaExtra_tau1`,
  `deltaExtra_tau1`), and the segment quantities of the chain (`seg_eq`).
-/
import EnzymeLoadingLean.Chain2
import EnzymeLoadingLean.VxDefs

namespace EL.Vx
open EL EL.Path EL.Chain Finset

variable (n : ℕ → ℝ)

/-! ### splitting products and weighted sums -/

theorem prI_split (a k b : ℕ) (hak : a ≤ k) (hkb : k ≤ b) : prI n a b = prI n a k * prI n k b := by
  unfold prI; rw [Finset.prod_Ico_consecutive _ hak hkb]

theorem WSI_split (f : ℕ → ℝ) (a k b : ℕ) (hak : a ≤ k) (hkb : k ≤ b) :
    WSI n f a b = WSI n f a k * prI n k b + WSI n f k b := by
  unfold WSI
  rw [← Finset.sum_Ico_consecutive _ hak hkb, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have : j + 1 ≤ k := by simp at hj; omega
  rw [prI_split n (j + 1) k b this hkb]; ring

theorem WSI_bot (f : ℕ → ℝ) (a b : ℕ) (h : a < b) : WSI n f a b = f a * prI n (a + 1) b + WSI n f (a + 1) b := by
  unfold WSI; rw [Finset.sum_eq_sum_Ico_succ_bot h]

theorem prI_bot (a b : ℕ) (h : a < b) : prI n a b = (n a + 1) * prI n (a + 1) b := by
  unfold prI; rw [Finset.prod_eq_prod_Ico_succ_bot h]

/-- the parity weight: odd tiers (p) or even tiers (¬p) -/
def parW (p : Bool) (j : ℕ) : ℝ := if p then oddW n j else evenW n j

@[simp] theorem parW_true : parW n true = oddW n := by funext j; simp [parW]
@[simp] theorem parW_false : parW n false = evenW n := by funext j; simp [parW]

theorem parW_split (p : Bool) (j : ℕ) : n j = parW n p j + parW n (!p) j := by
  cases p <;> simp [parW] <;> rw [split_parity n j] <;> ring

theorem parW_nonneg (hn : ∀ s, 1 ≤ n s) (p : Bool) (j : ℕ) : 0 ≤ parW n p j := by
  have := hn j
  cases p <;> simp only [parW, oddW, evenW] <;> split_ifs <;> linarith

theorem prI_eq_parW (a b : ℕ) (h : a ≤ b) (p : Bool) :
    prI n a b = 1 + WSI n (parW n p) a b + WSI n (parW n (!p)) a b := by
  rw [prI_telescope n a b h, add_assoc, ← WSI_add]; congr 2; funext j; exact parW_split n p j

/-! ### the stop-tier variables -/

def R0 (τ : ℕ) : ℝ := WSI n (oddW n) 1 τ
def R1 (τ : ℕ) : ℝ := WSI n (evenW n) 1 τ
def Ppre (τ : ℕ) : ℝ := prI n 1 τ
def Lam (τ m : ℕ) : ℝ := prI n (τ + 1) (m + 1)
def E1 (τ m : ℕ) : ℝ := WSI n (parW n (decide (Odd m))) (τ + 1) (m + 1)
def E2 (τ m : ℕ) : ℝ := WSI n (parW n (!decide (Odd m))) (τ + 1) (m + 1)

theorem Ppre_eq (τ : ℕ) (h : 1 ≤ τ) : Ppre n τ = 1 + R0 n τ + R1 n τ := by
  unfold Ppre R0 R1; have := prI_eq_parW n 1 τ h true; rw [Bool.not_true, parW_true, parW_false] at this; exact this

theorem Lam_eq (τ m : ℕ) (h : τ ≤ m) : Lam n τ m = 1 + E1 n τ m + E2 n τ m := by
  unfold Lam E1 E2; exact prI_eq_parW n _ _ (by omega) _

theorem R_nonneg (hn : ∀ s, 1 ≤ n s) (τ : ℕ) : 0 ≤ R0 n τ ∧ 0 ≤ R1 n τ := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  exact ⟨WSI_nonneg n h0 _ (fun j => by simpa [parW] using parW_nonneg n hn true j) _ _,
    WSI_nonneg n h0 _ (fun j => by simpa [parW] using parW_nonneg n hn false j) _ _⟩

theorem E_nonneg (hn : ∀ s, 1 ≤ n s) (τ m : ℕ) : 0 ≤ E1 n τ m ∧ 0 ≤ E2 n τ m := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  exact ⟨WSI_nonneg n h0 _ (parW_nonneg n hn _) _ _, WSI_nonneg n h0 _ (parW_nonneg n hn _) _ _⟩

/-- the top tier m belongs to E1: E1 ≥ n_m ≥ 1 when τ < m -/
theorem E1_ge_one (hn : ∀ s, 1 ≤ n s) (τ m : ℕ) (h : τ < m) : 1 ≤ E1 n τ m := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  unfold E1
  rw [WSI_succ n _ (τ + 1) m (by omega)]
  have h1 : parW n (decide (Odd m)) m = n m := by
    unfold parW oddW evenW
    rcases Nat.even_or_odd m with he | ho
    · simp [Nat.not_odd_iff_even.2 he, he]
    · simp [ho]
  rw [h1]
  have := WSI_nonneg n h0 (parW n (decide (Odd m))) (parW_nonneg n hn _) (τ + 1) m
  have := hn m
  nlinarith

theorem Pim_tau (τ m : ℕ) (h1 : 1 ≤ τ) (h2 : τ ≤ m) : Pim n m = Ppre n τ * (n τ + 1) * Lam n τ m := by
  unfold Pim Ppre Lam
  rw [prI_split n 1 τ (m + 1) h1 (by omega), prI_bot n τ (m + 1) (by omega)]; ring

theorem S0r_tau (τ m : ℕ) (h1 : 1 ≤ τ) (h2 : τ ≤ m) :
    S0r n m = R0 n τ * (n τ + 1) * Lam n τ m + (if Odd τ then n τ * Lam n τ m else 0) +
      (if Odd m then E1 n τ m else E2 n τ m) := by
  unfold S0r R0 Lam E1 E2
  rw [WSI_split n _ 1 τ (m + 1) h1 (by omega), WSI_bot n _ τ (m + 1) (by omega), prI_bot n τ (m + 1) (by omega)]
  have he : WSI n (oddW n) (τ + 1) (m + 1) =
      (if Odd m then WSI n (parW n (decide (Odd m))) (τ + 1) (m + 1) else WSI n (parW n (!decide (Odd m))) (τ + 1) (m + 1)) := by
    by_cases hm : Odd m <;> simp [hm]
  rw [he]; unfold oddW
  by_cases ht : Odd τ <;> simp [ht] <;> ring

theorem S1r_tau (τ m : ℕ) (h1 : 1 ≤ τ) (h2 : τ ≤ m) :
    S1r n m = R1 n τ * (n τ + 1) * Lam n τ m + (if Odd τ then 0 else n τ * Lam n τ m) +
      (if Odd m then E2 n τ m else E1 n τ m) := by
  unfold S1r R1 Lam E1 E2
  rw [WSI_split n _ 1 τ (m + 1) h1 (by omega), WSI_bot n _ τ (m + 1) (by omega), prI_bot n τ (m + 1) (by omega)]
  have he : WSI n (evenW n) (τ + 1) (m + 1) =
      (if Odd m then WSI n (parW n (!decide (Odd m))) (τ + 1) (m + 1) else WSI n (parW n (decide (Odd m))) (τ + 1) (m + 1)) := by
    by_cases hm : Odd m <;> simp [hm]
  rw [he]; unfold evenW
  by_cases ht : Odd τ
  · simp [ht, Nat.not_even_iff_odd.2 ht]; ring
  · simp [ht, Nat.not_odd_iff_even.1 ht]; ring

/-- the tier τ − 1 (τ ≥ 1): Π = (n₀ + 1) Ppre, X = Π + R0 -/
theorem cut_tau (τ : ℕ) (h1 : 1 ≤ τ) :
    PiT n (τ - 1) = (n 0 + 1) * Ppre n τ ∧ XT n (τ - 1) = (n 0 + 1) * Ppre n τ + R0 n τ := by
  have hP : PiT n (τ - 1) = (n 0 + 1) * Ppre n τ := by
    unfold PiT Ppre; rw [show τ - 1 + 1 = τ by omega, prI_zero n τ (by omega)]
  refine ⟨hP, ?_⟩
  unfold XT R0; rw [hP, show τ - 1 + 1 = τ by omega, WSI_bot_zero n _ τ (by omega)]
  simp [oddW]

theorem d_tau (τ : ℕ) (h1 : 1 ≤ τ) : d n τ = R0 n τ + (if Odd τ then 1 else 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, τ = k + 1 := ⟨τ - 1, by omega⟩
  rw [d_eq]; unfold R0
  by_cases hk : Even k
  · simp [hk, hk.add_one]
  · have : ¬ Odd (k + 1) := Nat.not_odd_iff_even.2 (Nat.not_even_iff_odd.1 hk).add_one
    simp [hk, this]

/-! ### β_τ and δ_τ -/

theorem M_tau (τ m : ℕ) (h2 : τ ≤ m) :
    M n (m + 3) τ = Lam n τ m * (n (m + 1) + 1) * (n (m + 2) + 1) := by
  unfold M Lam
  rw [prI_split n (τ + 1) (m + 1) (m + 3) (by omega) (by omega), show m + 3 = m + 2 + 1 by omega,
    prI_succ n (m + 1) (m + 2) (by omega), show m + 2 = m + 1 + 1 by omega, prI_succ n (m + 1) (m + 1) le_rfl,
    prI_self]; ring

theorem beta_tau (τ m : ℕ) (h1 : 1 ≤ τ) (h2 : τ ≤ m) :
    beta n (m + 3) τ = n τ * (((n 0 + 1) * Ppre n τ - (R0 n τ + (if Odd τ then 1 else 0))) * Lam n τ m *
        (n (m + 1) + 1) * (n (m + 2) + 1) * (n (m + 3) + 2) +
      2 * (R0 n τ + (if Odd τ then 1 else 0)) * Lam n τ m * (n (m + 1) + 1) * (n (m + 2) + 1) * (n (m + 3) + 1)) +
      (n (m + 1) + 1) * (n (m + 2) + 1) * ((n (m + 3) + 1) * E1 n τ m + E2 n τ m) +
      n (m + 1) * (n (m + 2) + 1) + n (m + 2) * (n (m + 3) + 1) := by
  have hc : c n τ = (n 0 + 1) * Ppre n τ - (R0 n τ + (if Odd τ then 1 else 0)) := by
    unfold c Pi Ppre; rw [prI_zero n τ (by omega), d_tau n τ h1]
  have hM := M_tau n τ m h2
  have hP : P n (m + 3) (τ + 1) = M n (m + 3) τ * (n (m + 3) + 1) := by
    unfold P M; rw [prI_succ n (τ + 1) (m + 3) (by omega)]
  have hsum : (∑ j ∈ Ico (τ + 1) (m + 3), n j *
      (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j)) =
      (n (m + 1) + 1) * (n (m + 2) + 1) * ((n (m + 3) + 1) * E1 n τ m + E2 n τ m) +
        n (m + 1) * (n (m + 2) + 1) + n (m + 2) * (n (m + 3) + 1) := by
    have hf : ∀ j ∈ Ico (τ + 1) (m + 3), n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j) =
        (n j * (if j % 2 = m % 2 then n (m + 3) + 1 else 1)) * prI n (j + 1) (m + 3) := by
      intro j hj
      have hj3 : j + 1 ≤ m + 3 := by simp at hj; omega
      have hpar : (m + 3 - 1) % 2 = m % 2 := by omega
      rw [hpar]; split_ifs
      · rw [P_eq n _ _ hj3]; ring
      · simp [M]
    rw [Finset.sum_congr rfl hf]
    change WSI n (fun j => n j * (if j % 2 = m % 2 then n (m + 3) + 1 else 1)) (τ + 1) (m + 3) = _
    rw [show m + 3 = (m + 2) + 1 by omega, WSI_succ n _ (τ + 1) (m + 2) (by omega),
      show m + 2 = (m + 1) + 1 by omega, WSI_succ n _ (τ + 1) (m + 1) (by omega)]
    have hfe : (fun j => n j * (if j % 2 = m % 2 then n (m + 3) + 1 else 1)) =
        fun j => (n (m + 3) + 1) * parW n (decide (Odd m)) j + parW n (!decide (Odd m)) j := by
      funext j; unfold parW oddW evenW
      rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd j with hj | hj
      · simp [Nat.not_odd_iff_even.2 hm, hj, Nat.not_odd_iff_even.2 hj, Nat.even_iff.1 hm, Nat.even_iff.1 hj]; ring
      · simp [Nat.not_odd_iff_even.2 hm, hj, Nat.not_even_iff_odd.2 hj, Nat.even_iff.1 hm, Nat.odd_iff.1 hj]
      · simp [hm, hj, Nat.not_odd_iff_even.2 hj, Nat.odd_iff.1 hm, Nat.even_iff.1 hj]
      · simp [hm, hj, Nat.not_even_iff_odd.2 hj, Nat.odd_iff.1 hm, Nat.odd_iff.1 hj]; ring
    rw [hfe, WSI_add, WSI_smul]
    have hm1 : (m + 1) % 2 ≠ m % 2 := by omega
    have hm2 : (m + 1 + 1) % 2 = m % 2 := by omega
    simp only [hm1, hm2, ite_true, ite_false, E1, E2]; ring
  unfold beta
  rw [hsum, hP, hM, hc, d_tau n τ h1]; ring

theorem delta_tau (τ m : ℕ) (h1 : 1 ≤ τ) (h2 : τ ≤ m) :
    delta n (m + 3) τ = (2 * n τ * ((n 0 + 1) * Ppre n τ) + 1) * Lam n τ m * (n (m + 1) + 1) * (n (m + 2) + 1) - 1 := by
  unfold delta; rw [M_tau n τ m h2]
  unfold Pi Ppre; rw [prI_zero n τ (by omega)]; ring

/-! ### the segment of the chain -/

theorem seg_eq (τ : ℕ) : ∀ s, τ ≤ s → seg n τ s =
    (prI n (τ + 1) (s + 1), WSI n (parW n (decide (Odd s))) (τ + 1) (s + 1), WSI n (parW n (!decide (Odd s))) (τ + 1) (s + 1))
  | s, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [seg_self, prI_self, WSI_empty, WSI_empty]
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [seg_succ n τ s' (by omega), seg_eq τ s' (by omega)]
      have hpar : decide (Odd (s' + 1)) = !decide (Odd s') := by
        rcases Nat.even_or_odd s' with he | ho
        · simp [he.add_one, Nat.not_odd_iff_even.2 he]
        · simp [ho, Nat.not_odd_iff_even.2 ho.add_one]
      rw [hpar, Bool.not_not, prI_succ n (τ + 1) (s' + 1) (by omega), WSI_succ n _ (τ + 1) (s' + 1) (by omega),
        WSI_succ n _ (τ + 1) (s' + 1) (by omega)]
      have e1 : parW n (!decide (Odd s')) (s' + 1) = n (s' + 1) := by
        unfold parW oddW evenW
        rcases Nat.even_or_odd s' with he | ho
        · simp [Nat.not_odd_iff_even.2 he, he.add_one]
        · simp [ho, Nat.not_odd_iff_even.2 ho.add_one, ho.add_one]
      have e2 : parW n (decide (Odd s')) (s' + 1) = 0 := by
        unfold parW oddW evenW
        rcases Nat.even_or_odd s' with he | ho
        · simp [Nat.not_odd_iff_even.2 he, Nat.not_even_iff_odd.2 he.add_one]
        · simp [ho, Nat.not_odd_iff_even.2 ho.add_one]
      rw [e1, e2]; simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

/-- the segment (τ, m + 1] of the chain from the segment (τ, m] (one more tier, of size n_{m+1}) -/
theorem seg_cut (τ m : ℕ) (h : τ ≤ m) :
    seg n τ (m + 1) = ((n (m + 1) + 1) * Lam n τ m, n (m + 1) + (n (m + 1) + 1) * E2 n τ m,
      (n (m + 1) + 1) * E1 n τ m) := by
  rw [seg_succ n τ m h, seg_eq n τ m h]; rfl

end EL.Vx

/-! ### the extra last form of even T in the slice τ = 1 (m even, m ≥ 2) -/

namespace EL.Vx
open EL EL.Path EL.Chain Finset

variable (n : ℕ → ℝ)

theorem prI_m3 (k m : ℕ) (h : k ≤ m + 1) : prI n k (m + 3) = prI n k (m + 1) * (n (m + 1) + 1) * (n (m + 2) + 1) := by
  rw [show m + 3 = m + 2 + 1 by omega, prI_succ n k (m + 2) (by omega), show m + 2 = m + 1 + 1 by omega,
    prI_succ n k (m + 1) h]

theorem oddW_WSI_23 (m : ℕ) (h : 2 ≤ m) : WSI n (oddW n) 2 (m + 1) = WSI n (oddW n) 3 (m + 1) := by
  rw [WSI_bot n _ 2 (m + 1) (by omega)]; simp [oddW, show ¬ Odd 2 by decide]

theorem betaExtra_tau1 (m : ℕ) (hm : Even m) (h2 : 2 ≤ m) :
    betaExtra n (m + 3) = n 0 * n 1 * Lam n 1 m * (n (m + 1) + 1) * (n (m + 2) + 1) * (n (m + 3) + 1) +
      n (m + 3) * (2 * ((n 1 * Lam n 1 m + E1 n 1 m) * (n (m + 1) + 1) * (n (m + 2) + 1) + n (m + 2)) + 1) +
      (E2 n 1 m * (n (m + 1) + 1) * (n (m + 2) + 1) + n (m + 1) * (n (m + 2) + 1)) * (n (m + 3) + 1) := by
  have ho : decide (Odd m) = false := by simp [Nat.not_odd_iff_even.2 hm]
  have hE1 : E1 n 1 m = WSI n (evenW n) 2 (m + 1) := by unfold E1; rw [ho, parW_false]
  have hE2 : E2 n 1 m = WSI n (oddW n) 3 (m + 1) := by
    unfold E2; rw [ho, Bool.not_false, parW_true]; exact oddW_WSI_23 n m h2
  have hP2 : P n (m + 3) 2 = Lam n 1 m * (n (m + 1) + 1) * (n (m + 2) + 1) * (n (m + 3) + 1) := by
    unfold P Lam; rw [prI_succ n 2 (m + 3) (by omega), prI_m3 n 2 m (by omega)]
  have he2 : e2 n (m + 3) = (n 1 * Lam n 1 m + E1 n 1 m) * (n (m + 1) + 1) * (n (m + 2) + 1) + n (m + 2) := by
    unfold e2
    rw [filter_sum]
    change n 1 * prI n 2 (m + 3) + WSI n (evenW n) 2 (m + 3) = _
    rw [prI_m3 n 2 m (by omega), show m + 3 = m + 2 + 1 by omega, WSI_succ n _ 2 (m + 2) (by omega),
      show m + 2 = m + 1 + 1 by omega, WSI_succ n _ 2 (m + 1) (by omega), hE1]
    have h1 : evenW n (m + 1) = 0 := by simp [evenW, Nat.not_even_iff_odd.2 hm.add_one]
    have h2' : evenW n (m + 1 + 1) = n (m + 1 + 1) := by simp [evenW, hm.add_one.add_one]
    rw [h1, h2']; unfold Lam; ring
  have hs : ∑ j ∈ (Ico 3 (m + 3 - 1)).filter Odd, n j * P n (m + 3) (j + 1) =
      (E2 n 1 m * (n (m + 1) + 1) + n (m + 1)) * (n (m + 2) + 1) * (n (m + 3) + 1) := by
    rw [filter_sum, show m + 3 - 1 = m + 2 by omega]
    have hf : ∀ j ∈ Ico 3 (m + 2), (if Odd j then n j else 0) * P n (m + 3) (j + 1) =
        oddW n j * prI n (j + 1) (m + 2) * ((n (m + 2) + 1) * (n (m + 3) + 1)) := by
      intro j hj
      have hj' : j + 1 ≤ m + 2 := by simp at hj; omega
      unfold P oddW
      rw [show m + 3 + 1 = m + 2 + 1 + 1 by omega, prI_succ n (j + 1) (m + 2 + 1) (by omega),
        prI_succ n (j + 1) (m + 2) hj']; ring
    rw [Finset.sum_congr rfl hf, ← Finset.sum_mul]
    change WSI n (oddW n) 3 (m + 2) * _ = _
    rw [show m + 2 = m + 1 + 1 by omega, WSI_succ n _ 3 (m + 1) (by omega), ← hE2]
    have h1 : oddW n (m + 1) = n (m + 1) := by simp [oddW, hm.add_one]
    rw [h1]; ring
  unfold betaExtra
  rw [hP2, he2, hs]; ring

theorem deltaExtra_tau1 (m : ℕ) (hm : Even m) (h2 : 2 ≤ m) :
    deltaExtra n (m + 3) = (n (m + 2) + 1) * (n 0 * n 1 * Lam n 1 m * (n (m + 1) + 1) +
      E2 n 1 m * (n (m + 1) + 1) + n (m + 1)) := by
  have ho : decide (Odd m) = false := by simp [Nat.not_odd_iff_even.2 hm]
  have hE2 : E2 n 1 m = WSI n (oddW n) 3 (m + 1) := by
    unfold E2; rw [ho, Bool.not_false, parW_true]; exact oddW_WSI_23 n m h2
  unfold deltaExtra
  rw [filter_sum, show m + 3 - 1 = m + 2 by omega]
  change (n (m + 2) + 1) * (n 0 * n 1 * prI n 2 (m + 2) + WSI n (oddW n) 3 (m + 2)) = _
  rw [show m + 2 = m + 1 + 1 by omega, prI_succ n 2 (m + 1) (by omega), WSI_succ n _ 3 (m + 1) (by omega), ← hE2]
  have h1 : oddW n (m + 1) = n (m + 1) := by simp [oddW, hm.add_one]
  rw [h1]; unfold Lam; ring

end EL.Vx
