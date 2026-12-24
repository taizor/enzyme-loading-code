/-
  Phase 39: Proposition S139 for the special last generators, alive and dead words together.

  Reduction.  The value is val01 + KP part.  The KP part is ≥ W π₁₈ (q_k − |q_l|₁ ≥ W for the special lasts, the KP
  invariant |π₁₆|, |π₁₇| ≤ π₁₈).  The chain invariant (`uchain_inv`) gives, for every word, the U part
  ≥ −(c + 1) Π X with Π = Π_{τ < s ≤ m + 3} (n_s + 1) and X the weight of the shifted stops:
  * a shift of the measured coordinate (C1 / FC stop from the measured row) leaves the KP lead ≥ the measured lead L;
  * a shift of the other coordinate leaves the KP lead ≥ the other lead O ≥ k (only needed when that lead is not zero);
  * the KP row alive since the start (all letters carriers) has π₁₈ ≥ π₀,₁₈ ≥ L + k (`carrier_grow`).
  So X ≤ π₁₈, and (c + 1) Π ≤ W (`W_ge_Pi`, from Ka · PiT + b c ≤ W + 1) closes: U + KP ≥ (W − (c + 1) Π) X ≥ 0.
  The dead words (π₁₈ = 0) are the case X = 0; no separate treatment of alive and dead words is needed.
-/
import EnzymeLoadingLean.S139Dead

namespace EL.S139
open Finset EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.Support EL.S64 EL.Path EL.PrefixKP EL.Letters

/-! ### (c + 1) Π ≤ W -/

theorem prI_split' (n : ℕ → ℝ) (a k b : ℕ) (hak : a ≤ k) (hkb : k ≤ b) : prI n a b = prI n a k * prI n k b := by
  unfold prI; rw [Finset.prod_Ico_consecutive _ hak hkb]

theorem W_ge_Pi (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (τ : ℕ)
    (hτ : τ ≤ m + 2) : (n (m + 3) + 1) * prI n (τ + 1) (m + 3) ≤ W := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  obtain ⟨h1, -⟩ := EL.Path.S89_all n m hn W hW
  have e1 : prI n 1 (m + 3) = prI n 1 (τ + 1) * prI n (τ + 1) (m + 3) := prI_split' n 1 (τ + 1) (m + 3) (by omega) (by omega)
  have e2 : prI n 1 (m + 3) = prI n 1 (m + 1) * (n (m + 1) + 1) * (n (m + 2) + 1) := by
    rw [show m + 3 = m + 2 + 1 from rfl, prI_succ n _ _ (by omega), show m + 2 = m + 1 + 1 from rfl,
      prI_succ n _ _ (by omega)]
  have e3 : PiT n m = (n 0 + 1) * prI n 1 (m + 1) := by
    unfold PiT; rw [prI_split' n 0 1 (m + 1) (by omega) (by omega), show (1 : ℕ) = 0 + 1 from rfl,
      prI_succ n _ _ le_rfl, prI_self]; ring
  have g1 := prI_ge_one n h0 1 (τ + 1)
  have g2 := prI_ge_one n h0 (τ + 1) (m + 3)
  have g3 := prI_ge_one n h0 1 (m + 1)
  have hP : prI n (τ + 1) (m + 3) ≤ prI n 1 (m + 3) := by rw [e1]; nlinarith
  have ha := hn (m + 1); have hb := hn (m + 2); have hc := hn (m + 3); have hn0 := hn 0
  set a := n (m + 1); set b := n (m + 2); set c := n (m + 3); set Q := prI n 1 (m + 1)
  rw [e3] at h1
  have k0 : (c + 1) * (b + 1) ≤ 2 * b * (c + 2) := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ b - 1) (by linarith : (0 : ℝ) ≤ c)]
  have k1 : (c + 1) * (b + 1) ≤ b * (c + 2) * (n 0 + 1) := by
    have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ n 0 + 1) (by nlinarith : (0 : ℝ) ≤ b * (c + 2))
    linarith
  have k2 : 0 ≤ (a + 1) * Q := by nlinarith
  have k3 := mul_le_mul_of_nonneg_left k1 k2
  have k4 : 0 ≤ b * c - 1 := by nlinarith
  have k5 := mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ c + 1)
  rw [e2] at k5
  nlinarith

/-! ### the U part with shifted stops -/

/-- the choice of the weight of the shifts, row PU (lead coordinate 1) -/
theorem pick_P (π0 π : ℕ → ℝ) (e1 e2 sh L k O : ℝ) (hL : π0 14 = L) (hO : π0 10 = O) (hL0 : 0 ≤ L) (hk0 : 0 ≤ k)
    (hO0 : 0 ≤ O) (hKPI : KPI π) (hsh : sh = 0 ∨ sh = 1) (hko : sh = 1 ∨ k ≤ O)
    (hK : KPc π0 π e1 e2 ∨ (e1 = 1 ∧ e2 = 1 ∧ L + k ≤ π 18)) :
    ∃ r : ℝ, 0 ≤ e1 ∧ e1 ≤ 1 ∧ 0 ≤ e2 ∧ e2 ≤ 1 ∧ 0 ≤ r ∧ e2 ≤ sh + r ∧ 0 ≤ L * e1 + k * r ∧
      L * e1 + k * r ≤ π 18 := by
  obtain ⟨h16, h17⟩ := hKPI
  have p0 : 0 ≤ π 18 := le_trans (abs_nonneg _) h16
  have hsh0 : 0 ≤ sh := by rcases hsh with rfl | rfl <;> norm_num
  rcases hK with ⟨A, B, C⟩ | ⟨rfl, rfl, h⟩
  · rcases A with rfl | ⟨rfl, -, a17⟩
    · rcases B with rfl | ⟨rfl, b16, -⟩
      · refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [mul_zero, mul_one, add_zero, zero_add]) <;> linarith
      · rcases hko with rfl | hko
        · refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [mul_zero, mul_one, add_zero, zero_add]) <;> linarith
        · rw [hO, abs_of_nonneg hO0] at b16
          refine ⟨1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [mul_zero, mul_one, add_zero, zero_add]) <;> linarith
    · rcases C with h | h
      · exact absurd h one_ne_zero
      · subst h
        rw [hL, abs_of_nonneg hL0] at a17
        refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [mul_zero, mul_one, add_zero, zero_add]) <;> linarith
  · refine ⟨1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [mul_zero, mul_one, add_zero, zero_add]) <;> linarith

/-- the choice of the weight of the shifts, row KU (lead coordinate 2) -/
theorem pick_K (π0 π : ℕ → ℝ) (e1 e2 sh L k O : ℝ) (hL : π0 10 = L) (hO : π0 14 = O) (hL0 : 0 ≤ L) (hk0 : 0 ≤ k)
    (hO0 : 0 ≤ O) (hKPI : KPI π) (hsh : sh = 0 ∨ sh = 1) (hko : sh = 1 ∨ k ≤ O)
    (hK : KPc π0 π e1 e2 ∨ (e1 = 1 ∧ e2 = 1 ∧ L + k ≤ π 18)) :
    ∃ r : ℝ, 0 ≤ e1 ∧ e1 ≤ 1 ∧ 0 ≤ e2 ∧ e2 ≤ 1 ∧ 0 ≤ r ∧ e1 ≤ sh + r ∧ 0 ≤ L * e2 + k * r ∧
      L * e2 + k * r ≤ π 18 := by
  obtain ⟨h16, h17⟩ := hKPI
  have p0 : 0 ≤ π 18 := le_trans (abs_nonneg _) h16
  have hsh0 : 0 ≤ sh := by rcases hsh with rfl | rfl <;> norm_num
  rcases hK with ⟨A, B, C⟩ | ⟨rfl, rfl, h⟩
  · rcases B with rfl | ⟨rfl, b16, -⟩
    · rcases A with rfl | ⟨rfl, -, a17⟩
      · refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [mul_zero, mul_one, add_zero, zero_add]) <;> linarith
      · rcases hko with rfl | hko
        · refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [mul_zero, mul_one, add_zero, zero_add]) <;> linarith
        · rw [hO, abs_of_nonneg hO0] at a17
          refine ⟨1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [mul_zero, mul_one, add_zero, zero_add]) <;> linarith
    · rcases C with h | h
      · subst h
        rw [hL, abs_of_nonneg hL0] at b16
        refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [mul_zero, mul_one, add_zero, zero_add]) <;> linarith
      · exact absurd h one_ne_zero
  · refine ⟨1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [mul_zero, mul_one, add_zero, zero_add]) <;> linarith

set_option maxHeartbeats 400000

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
include hn hW

/-- **U part, row PU, second component ≥ 0** -/
theorem alive_val_Ppos (y : Row) (π15 : ℝ) (τ : ℕ) (hτ : τ ≤ m + 2) (e1 e2 r : ℝ)
    (hU : UChain n (m + 2) τ e1 e2 y) (L k V sh : ℝ) (he15 : π15 = L * y.1 - k * y.2) (hL : 0 ≤ L) (hk : 0 ≤ k)
    (hsh0 : 0 ≤ sh) (he1 : 0 ≤ e1) (he2 : e2 ≤ sh + r)
    (hbr : 0 ≤ brP (n (m + 3)) W (n 0) L k 1 sh)
    (hcA : 0 ≤ coreP (n (m + 3)) W V L k 4 (brP (n (m + 3)) W (n 0) L k 1 sh))
    (hcB : 0 ≤ coreP (n (m + 3)) W V L k 2 (brP (n (m + 3)) W (n 0) L k 0 sh)) :
    0 ≤ V + (n (m + 3) + 1) * π15 + (n (m + 3) + 1) * prI n (τ + 1) (m + 3) * (L * e1 + k * r) := by
  obtain ⟨u1, -, -, u4⟩ := hU
  rw [show m + 2 + 1 = m + 3 from rfl] at u1 u4
  set P := prI n (τ + 1) (m + 3)
  have hP : 0 ≤ P := le_trans zero_le_one (prI_ge_one n (fun u => by linarith [hn u]) _ _)
  have i1 := mul_le_mul_of_nonneg_left u1 hL
  have i2 := mul_le_mul_of_nonneg_left u4 hk
  have i3 : k * (e2 * P) ≤ k * ((sh + r) * P) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he2 hP) hk
  have := dead_tau_pos n hn m W hW τ hτ L k V (-π15 - P * (L * e1 + k * r)) sh hL hk hsh0 hbr hcA hcB
    (by rw [he15]; nlinarith)
  nlinarith

/-- **U part, row PU, second component ≤ 0** (k = −π₁₃) -/
theorem alive_val_Pneg (y : Row) (π15 : ℝ) (τ : ℕ) (hτ : τ ≤ m + 2) (e1 e2 r : ℝ)
    (hU : UChain n (m + 2) τ e1 e2 y) (L k V sh : ℝ) (he15 : π15 = L * y.1 + k * y.2) (hL : 0 ≤ L) (hk : 0 ≤ k)
    (hsh0 : 0 ≤ sh) (he1 : 0 ≤ e1) (he2 : e2 ≤ sh + r)
    (hbr : 0 ≤ brP (n (m + 3)) W (n 0) L k 0 sh)
    (hcB : 0 ≤ coreP (n (m + 3)) W V L k 2 (brP (n (m + 3)) W (n 0) L k 0 sh)) :
    0 ≤ V + (n (m + 3) + 1) * π15 + (n (m + 3) + 1) * prI n (τ + 1) (m + 3) * (L * e1 + k * r) := by
  obtain ⟨u1, -, u3, -⟩ := hU
  rw [show m + 2 + 1 = m + 3 from rfl] at u1 u3
  set P := prI n (τ + 1) (m + 3)
  have hP : 0 ≤ P := le_trans zero_le_one (prI_ge_one n (fun u => by linarith [hn u]) _ _)
  have i1 := mul_le_mul_of_nonneg_left u1 hL
  have i2 := mul_le_mul_of_nonneg_left u3 hk
  have i3 : k * (e2 * P) ≤ k * ((sh + r) * P) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he2 hP) hk
  have := dead_tau_negS n hn m W hW τ hτ L k V (-π15 - P * (L * e1 + k * r)) sh hL hk hsh0 hbr hcB
    (by rw [he15]; nlinarith)
  nlinarith

/-- **U part, row KU, second component ≥ 0** (π₁₂ = k y₁ − L y₂) -/
theorem alive_val_Kpos (y : Row) (π12 : ℝ) (τ : ℕ) (hτ : τ ≤ m + 2) (e1 e2 r : ℝ)
    (hU : UChain n (m + 2) τ e1 e2 y) (L k V sh : ℝ) (he12 : π12 = k * y.1 - L * y.2) (hL : 0 ≤ L) (hk : 0 ≤ k)
    (hsh0 : 0 ≤ sh) (he2 : 0 ≤ e2) (he1 : e1 ≤ sh + r)
    (hbr : 0 ≤ brP (n (m + 3)) W (n 0) L k 1 sh)
    (hcA : 0 ≤ coreP (n (m + 3)) W V L k 4 (brP (n (m + 3)) W (n 0) L k 1 sh))
    (hcB : 0 ≤ coreP (n (m + 3)) W V L k 2 (brP (n (m + 3)) W (n 0) L k 0 sh)) :
    0 ≤ V - (n (m + 3) + 1) * π12 + (n (m + 3) + 1) * prI n (τ + 1) (m + 3) * (L * e2 + k * r) := by
  obtain ⟨-, u2, u3, -⟩ := hU
  rw [show m + 2 + 1 = m + 3 from rfl] at u2 u3
  set P := prI n (τ + 1) (m + 3)
  have hP : 0 ≤ P := le_trans zero_le_one (prI_ge_one n (fun u => by linarith [hn u]) _ _)
  have i1 := mul_le_mul_of_nonneg_left u3 hL
  have i2 := mul_le_mul_of_nonneg_left u2 hk
  have i3 : k * (e1 * P) ≤ k * ((sh + r) * P) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he1 hP) hk
  have := dead_tau_pos n hn m W hW τ hτ L k V (π12 - P * (L * e2 + k * r)) sh hL hk hsh0 hbr hcA hcB
    (by rw [he12]; nlinarith)
  nlinarith

/-- **U part, row KU, second component ≤ 0** (k = −π₁₁, π₁₂ = −k y₁ − L y₂) -/
theorem alive_val_Kneg (y : Row) (π12 : ℝ) (τ : ℕ) (hτ : τ ≤ m + 2) (e1 e2 r : ℝ)
    (hU : UChain n (m + 2) τ e1 e2 y) (L k V sh : ℝ) (he12 : π12 = -k * y.1 - L * y.2) (hL : 0 ≤ L) (hk : 0 ≤ k)
    (hsh0 : 0 ≤ sh) (he2 : 0 ≤ e2) (he1 : e1 ≤ sh + r)
    (hbr : 0 ≤ brP (n (m + 3)) W (n 0) L k 0 sh)
    (hcB : 0 ≤ coreP (n (m + 3)) W V L k 2 (brP (n (m + 3)) W (n 0) L k 0 sh)) :
    0 ≤ V - (n (m + 3) + 1) * π12 + (n (m + 3) + 1) * prI n (τ + 1) (m + 3) * (L * e2 + k * r) := by
  obtain ⟨u1, -, u3, -⟩ := hU
  rw [show m + 2 + 1 = m + 3 from rfl] at u1 u3
  set P := prI n (τ + 1) (m + 3)
  have hP : 0 ≤ P := le_trans zero_le_one (prI_ge_one n (fun u => by linarith [hn u]) _ _)
  have i1 := mul_le_mul_of_nonneg_left u3 hL
  have i2 := mul_le_mul_of_nonneg_left u1 hk
  have i3 : k * (e1 * P) ≤ k * ((sh + r) * P) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he1 hP) hk
  have := dead_tau_negS n hn m W hW τ hτ L k V (π12 - P * (L * e2 + k * r)) sh hL hk hsh0 hbr hcB
    (by rw [he12]; nlinarith)
  nlinarith

end

/-- the last step: U + KP ≥ (W − (c + 1) Π) X ≥ 0 -/
theorem combine (U KP P X p18 W c1 : ℝ) (hU : 0 ≤ U + c1 * P * X) (hKP : W * p18 ≤ KP) (hX : X ≤ p18)
    (hX0 : 0 ≤ X) (hP : c1 * P ≤ W) (hW0 : 0 ≤ W) : 0 ≤ U + KP := by
  have h1 : c1 * P * X ≤ W * X := mul_le_mul_of_nonneg_right hP hX0
  have h2 : W * X ≤ W * p18 := mul_le_mul_of_nonneg_left hX hW0
  linarith

end EL.S139
