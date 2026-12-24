/-
  Phase 37: the dead value of the special pairs of Proposition S139 from the chain invariant.

  `dead_tau_negS`: the τ elimination of Phase 36 for a second component of the opposite sign with a shifted stop
  (start families 23/24 and 40/41, whose other lead is zero).  `dead_val_*`: for a dead word (KP row zero at the cut),
  the chain invariant `uchain_inv` and the cores give V + (c + 1) (±kp) ≥ 0 for the measured U row (PU for the lasts
  175, 181, KU for 247, 255), in four forms (row PU or KU, second component ≥ 0 or ≤ 0).  The shift of a stop is
  excluded by the KP lead (`KPc`) unless the other lead is zero, and then the core with the shift is used.
-/
import EnzymeLoadingLean.S139DeadInv

namespace EL.S139
open EL EL.Path EL.S92 EL.Support

/-- the elimination of the stop value, second component of the opposite sign, with a shifted stop -/
theorem dead_alg_negS (c W V L k S A B γ β0 η e G br : ℝ) (hc : 0 ≤ c) (hx : 0 < (c + 1) * (W + 2) - 1)
    (hLk : 0 ≤ L + k) (hη : 0 ≤ η) (hW : 0 ≤ W + 1)
    (hQ : 0 ≤ (W + 1) ^ 2 - β0 * ((c + 1) * (W + 2) - 1) - γ * (A * ((c + 1) * (W + 2) - 1) + B * (W + 1)) -
      η * (W + 1))
    (hS : S ≤ (L + k) * (γ * A + β0) + k * e)
    (hB : G * br ≤ γ * B * ((L + k) * (W + 1)) - ((c + 1) * (W + 2) - 1) * k * e)
    (hcore : 0 ≤ coreP c W V L k G br) : (c + 1) * S ≤ V := by
  set x := (c + 1) * (W + 2) - 1 with hxdef
  have hc1 : 0 ≤ c + 1 := by linarith
  have e1 : x * (V - (c + 1) * S) = coreP c W V L k G br - (c + 1) * G * br +
      (c + 1) * x * ((L + k) * (γ * A + β0) + k * e - S) +
      (c + 1) * (L + k) * ((W + 1) ^ 2 - β0 * x - γ * (A * x + B * (W + 1)) - η * (W + 1)) +
      (c + 1) * (γ * B * ((L + k) * (W + 1)) - x * k * e) + (c + 1) * ((L + k) * η * (W + 1)) := by
    rw [hxdef]; unfold coreP; ring
  have t1 : 0 ≤ (c + 1) * x * ((L + k) * (γ * A + β0) + k * e - S) :=
    mul_nonneg (mul_nonneg hc1 hx.le) (by linarith)
  have t2 : 0 ≤ (c + 1) * (L + k) * ((W + 1) ^ 2 - β0 * x - γ * (A * x + B * (W + 1)) - η * (W + 1)) :=
    mul_nonneg (mul_nonneg hc1 hLk) hQ
  have t4 : 0 ≤ (c + 1) * ((L + k) * η * (W + 1)) := mul_nonneg hc1 (mul_nonneg (mul_nonneg hLk hη) hW)
  have t5 : (c + 1) * (G * br) ≤ (c + 1) * (γ * B * ((L + k) * (W + 1)) - x * k * e) :=
    mul_le_mul_of_nonneg_left (by rw [hxdef]; linarith) hc1
  have h : 0 ≤ x * (V - (c + 1) * S) := by rw [e1]; nlinarith
  have := (mul_nonneg_iff_of_pos_left hx).1 h
  linarith

/-! ### the dead value of the measured U row -/

theorem e_zero_of (π0 π : ℕ → ℝ) (e : ℝ) (a b : ℕ) (hz16 : π 16 = 0) (hz : π 17 = 0) (hL : π0 a ≠ 0 ∨ π0 b ≠ 0)
    (h : e = 0 ∨ (e = 1 ∧ |π 16| = |π0 a| ∧ |π 17| = |π0 b|)) : e = 0 := by
  rcases h with h | ⟨-, h16, h17⟩
  · exact h
  · exfalso; rw [hz, abs_zero] at h17; rw [hz16, abs_zero] at h16
    rcases hL with hL | hL
    · exact hL (abs_eq_zero.1 h16.symm)
    · exact hL (abs_eq_zero.1 h17.symm)

theorem e_le_of (π0 π : ℕ → ℝ) (e sh : ℝ) (a b : ℕ) (hz : π 16 = 0) (hsh0 : 0 ≤ sh) (hsh : 1 ≤ sh ∨ π0 a ≠ 0)
    (h : e = 0 ∨ (e = 1 ∧ |π 16| = |π0 a| ∧ |π 17| = |π0 b|)) : 0 ≤ e ∧ e ≤ sh := by
  rcases h with rfl | ⟨rfl, h16, -⟩
  · exact ⟨le_rfl, hsh0⟩
  · rcases hsh with h | h
    · exact ⟨zero_le_one, h⟩
    · exfalso; rw [hz, abs_zero] at h16; exact h (abs_eq_zero.1 h16.symm)

theorem e_le_of' (π0 π : ℕ → ℝ) (e sh : ℝ) (a b : ℕ) (hz : π 17 = 0) (hsh0 : 0 ≤ sh) (hsh : 1 ≤ sh ∨ π0 b ≠ 0)
    (h : e = 0 ∨ (e = 1 ∧ |π 16| = |π0 a| ∧ |π 17| = |π0 b|)) : 0 ≤ e ∧ e ≤ sh := by
  rcases h with rfl | ⟨rfl, -, h17⟩
  · exact ⟨le_rfl, hsh0⟩
  · rcases hsh with h | h
    · exact ⟨zero_le_one, h⟩
    · exfalso; rw [hz, abs_zero] at h17; exact h (abs_eq_zero.1 h17.symm)

set_option maxHeartbeats 400000

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
include hn hW

/-- **the dead value, second component of the opposite sign, shifted stop** -/
theorem dead_tau_negS (τ : ℕ) (hτ : τ ≤ m + 2) (L k V S sh : ℝ) (hL : 0 ≤ L) (hk : 0 ≤ k) (hsh0 : 0 ≤ sh)
    (hbr : 0 ≤ brP (n (m + 3)) W (n 0) L k 0 sh)
    (hcB : 0 ≤ coreP (n (m + 3)) W V L k 2 (brP (n (m + 3)) W (n 0) L k 0 sh))
    (hS : S ≤ (L + k) * Am n τ (m + 2) + k * (sh * prI n (τ + 1) (m + 3))) : (n (m + 3) + 1) * S ≤ V := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  obtain ⟨-, -, hc1, hDW⟩ := dom_S139 n hn m W hW
  set a := n (m + 1) with ha
  set b := n (m + 2) with hb
  set cc := n (m + 3) with hcc
  set n0 := n 0 with hn0
  have ha1 := hn (m + 1); have hb1 := hn (m + 2); have hn01 := hn 0
  have hW0 : 0 ≤ W := by nlinarith
  have hx : 0 < (cc + 1) * (W + 2) - 1 := by nlinarith
  set x := (cc + 1) * (W + 2) - 1 with hxdef
  have hLz : 0 ≤ (L + k) * (W + 1) := mul_nonneg (by linarith) (by linarith)
  have hbrE : brP cc W n0 L k 0 sh = n0 * ((L + k) * (W + 1)) - sh * x * k := by unfold brP; ring
  have hsxk : 0 ≤ sh * x * k := mul_nonneg (mul_nonneg hsh0 hx.le) hk
  rcases (show τ ≤ m ∨ τ = m + 1 ∨ τ = m + 2 by omega) with h | rfl | rfl
  · have eAm : Am n τ (m + 2) = (a + 1) * (b + 1) * Am n τ m + b := by
      rw [show m + 2 = m + 1 + 1 from rfl, Am_succ n τ (m + 1) (by omega), Ap_succ n τ m h]; ring
    have hQ := Qj_nonneg n m W hW τ (by omega)
    rw [Q_link n τ m h W] at hQ
    simp only [← ha, ← hb, ← hcc] at hQ
    have hBp := Bp_ge n hn τ m
    have hPp1 : 1 ≤ prI n (τ + 1) (m + 1) := prI_ge_one n h0 _ _
    set Pp := prI n (τ + 1) (m + 1) with hPp
    have eP : prI n (τ + 1) (m + 3) = (a + 1) * (b + 1) * Pp := by
      rw [show m + 3 = m + 2 + 1 from rfl, prI_succ n _ _ (by omega), show m + 2 = m + 1 + 1 from rfl,
        prI_succ n _ _ (by omega)]; ring
    rw [eAm, eP] at hS
    refine dead_alg_negS cc W V L k S (Am n τ m) (Bp n τ m) ((a + 1) * (b + 1)) b ((b + 1) * a)
      (sh * ((a + 1) * (b + 1) * Pp)) 2 (brP cc W n0 L k 0 sh) (by linarith) hx (by linarith) (by nlinarith)
      (by linarith) (by rw [← hxdef] at hQ ⊢; linarith) (by linarith) ?_ hcB
    rw [hbrE]; rw [hbrE] at hbr
    have hγ : 4 ≤ (a + 1) * (b + 1) := by nlinarith
    have q1 : (a + 1) * (b + 1) * (n0 * Pp) ≤ (a + 1) * (b + 1) * Bp n τ m :=
      mul_le_mul_of_nonneg_left hBp (by linarith)
    have q2 := mul_le_mul_of_nonneg_right q1 hLz
    have q3 : 2 * (n0 * ((L + k) * (W + 1)) - sh * x * k) ≤
        (a + 1) * (b + 1) * Pp * (n0 * ((L + k) * (W + 1)) - sh * x * k) :=
      mul_le_mul_of_nonneg_right (by have := mul_le_mul hγ hPp1 (by norm_num) (by linarith); linarith) hbr
    linarith
  · have eAm : Am n (m + 1) (m + 2) = (b + 1) * sc n (m + 1) + b := by
      rw [show m + 2 = m + 1 + 1 from rfl, Am_succ n (m + 1) (m + 1) le_rfl, Ap_self]
    have hQ := Qj_nonneg n m W hW (m + 1) (by omega)
    rw [Q_link1 n m W] at hQ
    simp only [← ha, ← hb, ← hcc] at hQ
    have hB := c_ge_n0' n hn (m + 1)
    have eP : prI n (m + 1 + 1) (m + 3) = b + 1 := by
      rw [show m + 3 = m + 2 + 1 from rfl, prI_succ n _ _ (by omega), show m + 1 + 1 = m + 2 from rfl, prI_self]; ring
    rw [eAm, eP] at hS
    refine dead_alg_negS cc W V L k S (sc n (m + 1)) (a * c n (m + 1)) (b + 1) b 0 (sh * (b + 1)) 2
      (brP cc W n0 L k 0 sh) (by linarith) hx (by linarith) le_rfl (by linarith)
      (by rw [← hxdef] at hQ ⊢; linarith) (by linarith) ?_ hcB
    rw [hbrE]; rw [hbrE] at hbr
    have q1 := mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ b + 1)
    have q2 := mul_le_mul_of_nonneg_right q1 hLz
    have q3 : 2 * (n0 * ((L + k) * (W + 1)) - sh * x * k) ≤ (b + 1) * (n0 * ((L + k) * (W + 1)) - sh * x * k) :=
      mul_le_mul_of_nonneg_right (by linarith) hbr
    linarith
  · have hQ := Qj_nonneg n m W hW (m + 2) (by omega)
    rw [Q_link2 n m W] at hQ
    simp only [← hb, ← hcc] at hQ
    have hB := c2_ge n hn m
    rw [Am_self, prI_self] at hS
    refine dead_alg_negS cc W V L k S (sc n (m + 2)) (b * c n (m + 2)) 1 0 0 sh 2
      (brP cc W n0 L k 0 sh) (by linarith) hx (by linarith) le_rfl (by linarith)
      (by rw [← hxdef] at hQ ⊢; linarith) (by linarith) ?_ hcB
    rw [hbrE]
    have q2 := mul_le_mul_of_nonneg_right hB hLz
    linarith


/-- **dead value, row PU, second component ≥ 0** (last generators 175, 181) -/
theorem dead_val_Ppos (π0 π : ℕ → ℝ) (G : ℝ) (w Y : Row) (τ : ℕ) (hτ : τ ≤ m + 2) (e1 e2 : ℝ)
    (hA : Alive2 π0 π G w) (hK : KPc π0 π e1 e2) (hz : KPz π) (hU : UChain n (m + 2) τ e1 e2 (G • Y + w))
    (hY : π0 15 = π0 14 * Y.1 - π0 13 * Y.2) (V sh : ℝ) (hL : 0 < π0 14) (hk : 0 ≤ π0 13) (hsh0 : 0 ≤ sh)
    (hsh : 1 ≤ sh ∨ π0 10 ≠ 0)
    (hbr : 0 ≤ brP (n (m + 3)) W (n 0) (π0 14) (π0 13) 1 sh)
    (hcA : 0 ≤ coreP (n (m + 3)) W V (π0 14) (π0 13) 4 (brP (n (m + 3)) W (n 0) (π0 14) (π0 13) 1 sh))
    (hcB : 0 ≤ coreP (n (m + 3)) W V (π0 14) (π0 13) 2 (brP (n (m + 3)) W (n 0) (π0 14) (π0 13) 0 sh)) :
    0 ≤ V + (n (m + 3) + 1) * π 15 := by
  obtain ⟨z16, z17, -⟩ := hz
  have e15 := (kp_ratio π0 π G w hA Y).2 hY
  have he1 := e_zero_of π0 π e1 13 14 z16 z17 (Or.inr hL.ne') hK.1
  obtain ⟨he2a, he2b⟩ := e_le_of π0 π e2 sh 10 11 z16 hsh0 hsh hK.2.1
  obtain ⟨u1, -, -, u4⟩ := hU
  rw [show m + 2 + 1 = m + 3 from rfl, he1, zero_mul, add_zero] at *
  set P := prI n (τ + 1) (m + 3)
  have hP : 0 ≤ P := le_trans zero_le_one (prI_ge_one n (fun u => by linarith [hn u]) _ _)
  have i1 := mul_le_mul_of_nonneg_left u1 hL.le
  have i2 : π0 13 * (G • Y + w).2 ≤ π0 13 * (Ap n τ (m + 2) + sh * P) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right he2b hP]) hk
  have := dead_tau_pos n hn m W hW τ hτ (π0 14) (π0 13) V (-π 15) sh hL.le hk hsh0 hbr hcA hcB
    (by rw [e15]; linarith)
  linarith

/-- **dead value, row PU, second component ≤ 0** -/
theorem dead_val_Pneg (π0 π : ℕ → ℝ) (G : ℝ) (w Y : Row) (τ : ℕ) (hτ : τ ≤ m + 2) (e1 e2 : ℝ)
    (hA : Alive2 π0 π G w) (hK : KPc π0 π e1 e2) (hz : KPz π) (hU : UChain n (m + 2) τ e1 e2 (G • Y + w))
    (hY : π0 15 = π0 14 * Y.1 - π0 13 * Y.2) (V sh : ℝ) (hL : 0 < π0 14) (hk : π0 13 ≤ 0) (hsh0 : 0 ≤ sh)
    (hsh : 1 ≤ sh ∨ π0 10 ≠ 0)
    (hbr : 0 ≤ brP (n (m + 3)) W (n 0) (π0 14) (-π0 13) 0 sh)
    (hcB : 0 ≤ coreP (n (m + 3)) W V (π0 14) (-π0 13) 2 (brP (n (m + 3)) W (n 0) (π0 14) (-π0 13) 0 sh)) :
    0 ≤ V + (n (m + 3) + 1) * π 15 := by
  obtain ⟨z16, z17, -⟩ := hz
  have e15 := (kp_ratio π0 π G w hA Y).2 hY
  have he1 := e_zero_of π0 π e1 13 14 z16 z17 (Or.inr hL.ne') hK.1
  obtain ⟨he2a, he2b⟩ := e_le_of π0 π e2 sh 10 11 z16 hsh0 hsh hK.2.1
  obtain ⟨u1, -, u3, -⟩ := hU
  rw [show m + 2 + 1 = m + 3 from rfl, he1, zero_mul, add_zero] at *
  set P := prI n (τ + 1) (m + 3)
  have hP : 0 ≤ P := le_trans zero_le_one (prI_ge_one n (fun u => by linarith [hn u]) _ _)
  have i1 := mul_le_mul_of_nonneg_left u1 hL.le
  have i2 : -π0 13 * -(G • Y + w).2 ≤ -π0 13 * (Am n τ (m + 2) + sh * P) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right he2b hP]) (by linarith)
  have := dead_tau_negS n hn m W hW τ hτ (π0 14) (-π0 13) V (-π 15) sh hL.le (by linarith) hsh0 hbr hcB
    (by rw [e15]; linarith)
  linarith

/-- **dead value, row KU, second component ≥ 0** (last generators 247, 255) -/
theorem dead_val_Kpos (π0 π : ℕ → ℝ) (G : ℝ) (w Y : Row) (τ : ℕ) (hτ : τ ≤ m + 2) (e1 e2 : ℝ)
    (hA : Alive2 π0 π G w) (hK : KPc π0 π e1 e2) (hz : KPz π) (hU : UChain n (m + 2) τ e1 e2 (G • Y + w))
    (hY : π0 12 = π0 11 * Y.1 - π0 10 * Y.2) (V sh : ℝ) (hL : 0 < π0 10) (hk : 0 ≤ π0 11) (hsh0 : 0 ≤ sh)
    (hsh : 1 ≤ sh ∨ π0 14 ≠ 0)
    (hbr : 0 ≤ brP (n (m + 3)) W (n 0) (π0 10) (π0 11) 1 sh)
    (hcA : 0 ≤ coreP (n (m + 3)) W V (π0 10) (π0 11) 4 (brP (n (m + 3)) W (n 0) (π0 10) (π0 11) 1 sh))
    (hcB : 0 ≤ coreP (n (m + 3)) W V (π0 10) (π0 11) 2 (brP (n (m + 3)) W (n 0) (π0 10) (π0 11) 0 sh)) :
    0 ≤ V - (n (m + 3) + 1) * π 12 := by
  obtain ⟨z16, z17, -⟩ := hz
  have e12 := (kp_ratio π0 π G w hA Y).1 hY
  have he2 := e_zero_of π0 π e2 10 11 z16 z17 (Or.inl hL.ne') hK.2.1
  obtain ⟨he1a, he1b⟩ := e_le_of' π0 π e1 sh 13 14 z17 hsh0 hsh hK.1
  obtain ⟨-, u2, u3, -⟩ := hU
  rw [show m + 2 + 1 = m + 3 from rfl, he2, zero_mul, add_zero] at *
  set P := prI n (τ + 1) (m + 3)
  have hP : 0 ≤ P := le_trans zero_le_one (prI_ge_one n (fun u => by linarith [hn u]) _ _)
  have i1 := mul_le_mul_of_nonneg_left u3 hL.le
  have i2 : π0 11 * (G • Y + w).1 ≤ π0 11 * (Ap n τ (m + 2) + sh * P) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right he1b hP]) hk
  have := dead_tau_pos n hn m W hW τ hτ (π0 10) (π0 11) V (π 12) sh hL.le hk hsh0 hbr hcA hcB
    (by rw [e12]; linarith)
  linarith

/-- **dead value, row KU, second component ≤ 0** -/
theorem dead_val_Kneg (π0 π : ℕ → ℝ) (G : ℝ) (w Y : Row) (τ : ℕ) (hτ : τ ≤ m + 2) (e1 e2 : ℝ)
    (hA : Alive2 π0 π G w) (hK : KPc π0 π e1 e2) (hz : KPz π) (hU : UChain n (m + 2) τ e1 e2 (G • Y + w))
    (hY : π0 12 = π0 11 * Y.1 - π0 10 * Y.2) (V sh : ℝ) (hL : 0 < π0 10) (hk : π0 11 ≤ 0) (hsh0 : 0 ≤ sh)
    (hsh : 1 ≤ sh ∨ π0 14 ≠ 0)
    (hbr : 0 ≤ brP (n (m + 3)) W (n 0) (π0 10) (-π0 11) 0 sh)
    (hcB : 0 ≤ coreP (n (m + 3)) W V (π0 10) (-π0 11) 2 (brP (n (m + 3)) W (n 0) (π0 10) (-π0 11) 0 sh)) :
    0 ≤ V - (n (m + 3) + 1) * π 12 := by
  obtain ⟨z16, z17, -⟩ := hz
  have e12 := (kp_ratio π0 π G w hA Y).1 hY
  have he2 := e_zero_of π0 π e2 10 11 z16 z17 (Or.inl hL.ne') hK.2.1
  obtain ⟨he1a, he1b⟩ := e_le_of' π0 π e1 sh 13 14 z17 hsh0 hsh hK.1
  obtain ⟨u1, -, u3, -⟩ := hU
  rw [show m + 2 + 1 = m + 3 from rfl, he2, zero_mul, add_zero] at *
  set P := prI n (τ + 1) (m + 3)
  have hP : 0 ≤ P := le_trans zero_le_one (prI_ge_one n (fun u => by linarith [hn u]) _ _)
  have i1 := mul_le_mul_of_nonneg_left u3 hL.le
  have i2 : -π0 11 * -(G • Y + w).1 ≤ -π0 11 * (Am n τ (m + 2) + sh * P) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right he1b hP]) (by linarith)
  have := dead_tau_negS n hn m W hW τ hτ (π0 10) (-π0 11) V (π 12) sh hL.le (by linarith) hsh0 hbr hcB
    (by rw [e12]; linarith)
  linarith

end

end EL.S139
