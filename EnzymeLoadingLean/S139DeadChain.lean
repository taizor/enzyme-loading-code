/-
  Phase 36: the dead case of the special lasts, the chain side (τ elimination for every stop tier τ ≤ m + 2).

  The stop tier τ of a dead word ranges over 0..m + 2 (the middle tiers).  The three regimes:
  * τ ≤ m: the chains Am τ (m + 2) = γ A + β₀, Ap τ (m + 2) ≤ γ (A + B) + η with A = Am τ m, B = Bp τ m,
    γ = (a + 1)(b + 1), β₀ = b, η = (b + 1) a (a = n_{m+1}, b = n_{m+2}) and Q at τ from `Q_link` (S92Chain);
  * τ = m + 1: Am = (b + 1) sc + b, Ap = (b + 1) sc, Q = z² - b x - (b + 1)(sc x + a c_{m+1} z) (`Q_link1`);
  * τ = m + 2: Am = Ap = sc, Q = z² - (sc x + b c_{m+2} z) (`Q_link2`).
  In each regime B ≥ n₀ · (product) (`c_ge_n0`), which gives the second chain the weight G = 4 or 2 of the cores.
-/
import EnzymeLoadingLean.S92
import EnzymeLoadingLean.S139Step1
import EnzymeLoadingLean.S139DeadAlg

namespace EL.S139
open Finset EL EL.Path EL.S92

/-! ### the quadratic at the stop tiers m + 1 and m + 2 -/

theorem Q_link1 (n : ℕ → ℝ) (m : ℕ) (W : ℝ) :
    Q (beta n (m + 3) (m + 1)) (delta n (m + 3) (m + 1)) W = (W + 1) ^ 2 - n (m + 2) * ((n (m + 3) + 1) * (W + 2) - 1) -
      (n (m + 2) + 1) * (sc n (m + 1) * ((n (m + 3) + 1) * (W + 2) - 1) + n (m + 1) * c n (m + 1) * (W + 1)) := by
  have hs : ∑ j ∈ Ico (m + 1 + 1) (m + 3), n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j) =
      n (m + 2) * (n (m + 3) + 1) := by
    rw [show m + 1 + 1 = m + 2 by omega, show m + 3 = m + 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      Finset.Ico_self, Finset.sum_empty, if_pos (by omega)]
    unfold P; rw [prI_succ n _ _ (by omega), prI_self]; ring
  have hM : M n (m + 3) (m + 1) = n (m + 2) + 1 := by
    unfold M; rw [show m + 3 = m + 2 + 1 by omega, prI_succ n _ _ (by omega), prI_self]; ring
  have hP : P n (m + 3) (m + 1 + 1) = (n (m + 2) + 1) * (n (m + 3) + 1) := by
    unfold P; rw [show m + 3 + 1 = m + 2 + 1 + 1 by omega, show m + 1 + 1 = m + 2 by omega, prI_succ n _ _ (by omega),
      prI_succ n _ _ (by omega), prI_self]; ring
  have hPi : Pi n (m + 1) = c n (m + 1) + d n (m + 1) := by unfold c; ring
  unfold Q beta delta sc; rw [hs, hM, hP, hPi]; ring

theorem Q_link2 (n : ℕ → ℝ) (m : ℕ) (W : ℝ) :
    Q (beta n (m + 3) (m + 2)) (delta n (m + 3) (m + 2)) W = (W + 1) ^ 2 -
      (sc n (m + 2) * ((n (m + 3) + 1) * (W + 2) - 1) + n (m + 2) * c n (m + 2) * (W + 1)) := by
  have hs : ∑ j ∈ Ico (m + 2 + 1) (m + 3), n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j) =
      0 := by rw [show m + 2 + 1 = m + 3 by omega, Finset.Ico_self, Finset.sum_empty]
  have hM : M n (m + 3) (m + 2) = 1 := by unfold M; rw [show m + 2 + 1 = m + 3 by omega, prI_self]
  have hP : P n (m + 3) (m + 2 + 1) = n (m + 3) + 1 := by
    unfold P; rw [show m + 2 + 1 = m + 3 by omega, prI_succ n _ _ (by omega), prI_self]; ring
  have hPi : Pi n (m + 2) = c n (m + 2) + d n (m + 2) := by unfold c; ring
  unfold Q beta delta sc; rw [hs, hM, hP, hPi]; ring

theorem Qj_nonneg (n : ℕ → ℝ) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (j : ℕ) (hj : j < m + 3) :
    0 ≤ Q (beta n (m + 3) j) (delta n (m + 3) j) W := by
  apply Q_nonneg_of_ge
  refine le_trans ?_ hW
  unfold WstarT; rw [show m + 4 - 1 = m + 3 by omega]
  split_ifs
  · exact EL.H1.le_WstarOdd_rule n (m + 3) j hj
  · exact EL.H1.le_WstarEven_rule n (m + 3) j hj

/-! ### the lower bounds of the second chain -/

theorem c_ge_n0 (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (k : ℕ) : n 0 * prI (EL.H1.sh n) 0 k ≤ c n (k + 1) := by
  rw [EL.H1.c_sh]
  have := d_nonneg (EL.H1.sh n) (fun u => hn (u + 1)) k
  unfold Pi; linarith

theorem c_ge_n0' (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (τ : ℕ) : n 0 ≤ n τ * c n τ := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  rcases τ with _ | k
  · simp [c, Pi, d, prI_self]
  · have h1 := c_ge_n0 n hn k
    have h2 := prI_ge_one (EL.H1.sh n) (fun u => h0 (u + 1)) 0 k
    have h3 := hn (k + 1)
    have h4 : n 0 ≤ c n (k + 1) := by nlinarith [hn 0]
    have := mul_le_mul_of_nonneg_right h3 (by linarith [hn 0] : (0 : ℝ) ≤ c n (k + 1))
    linarith

theorem Bp_ge (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (τ m : ℕ) :
    n 0 * prI n (τ + 1) (m + 1) ≤ Bp n τ m := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hw : 0 ≤ WSI n (othW n m) (τ + 1) (m + 1) := by
    apply WSI_nonneg n h0; intro j; rw [othW_eq]; split_ifs <;> simp [h0 j]
  have := mul_le_mul_of_nonneg_right (c_ge_n0' n hn τ) (prI_ge_one n h0 (τ + 1) (m + 1) |> le_trans zero_le_one)
  unfold Bp; nlinarith

theorem c2_ge (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) : 2 * n 0 ≤ n (m + 2) * c n (m + 2) := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have h1 := c_ge_n0 n hn (m + 1)
  have h2 : 2 ≤ prI (EL.H1.sh n) 0 (m + 1) := by
    rw [prI_succ _ 0 m (by omega)]
    have := prI_ge_one (EL.H1.sh n) (fun u => h0 (u + 1)) 0 m
    have := hn (m + 1); simp only [EL.H1.sh] at *; nlinarith
  have h3 := hn (m + 2)
  have h4 : 2 * n 0 ≤ c n (m + 2) := by nlinarith [hn 0]
  have := mul_le_mul_of_nonneg_right h3 (by linarith [hn 0] : (0 : ℝ) ≤ c n (m + 2))
  linarith

theorem Ap_le_Am_Bp (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (τ m : ℕ) : Ap n τ m ≤ Am n τ m + Bp n τ m := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hw : 0 ≤ WSI n (sameW n m) (τ + 1) (m + 1) := by
    apply WSI_nonneg n h0; intro j; rw [sameW_eq]; split_ifs <;> simp [h0 j]
  have hc : 0 ≤ n τ * c n τ * prI n (τ + 1) (m + 1) := by
    have := c_ge_n0' n hn τ; have := prI_ge_one n h0 (τ + 1) (m + 1); nlinarith [hn 0]
  unfold Ap Am Bp; linarith

end EL.S139

namespace EL.S139
open Finset EL EL.Path EL.S92

/-! ### the dead bound for every stop tier -/

set_option maxHeartbeats 400000

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
include hn hW

/-- **the dead value, second component of the sign of the lead**: for every stop tier τ ≤ m + 2 -/
theorem dead_tau_pos (τ : ℕ) (hτ : τ ≤ m + 2) (L k V S sh : ℝ) (hL : 0 ≤ L) (hk : 0 ≤ k) (hsh0 : 0 ≤ sh)
    (hbr : 0 ≤ brP (n (m + 3)) W (n 0) L k 1 sh)
    (hcA : 0 ≤ coreP (n (m + 3)) W V L k 4 (brP (n (m + 3)) W (n 0) L k 1 sh))
    (hcB : 0 ≤ coreP (n (m + 3)) W V L k 2 (brP (n (m + 3)) W (n 0) L k 0 sh))
    (hS : S ≤ L * Am n τ (m + 2) + k * (Ap n τ (m + 2) + sh * prI n (τ + 1) (m + 3))) :
    (n (m + 3) + 1) * S ≤ V := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hD := dom_S139 n hn m W hW
  obtain ⟨-, -, hc1, hDW⟩ := hD
  set a := n (m + 1) with ha
  set b := n (m + 2) with hb
  set cc := n (m + 3) with hcc
  set n0 := n 0 with hn0
  have ha1 := hn (m + 1); have hb1 := hn (m + 2); have hn01 := hn 0
  have hW0 : 0 ≤ W := by nlinarith
  have hx : 0 < (cc + 1) * (W + 2) - 1 := by nlinarith
  set x := (cc + 1) * (W + 2) - 1 with hxdef
  have hxk : 0 ≤ x * k := mul_nonneg hx.le hk
  -- the bracket with θ = 1 and the condition
  have hcond : 0 ≤ (L + k) * (W + 1) - k * x := by
    unfold brP at hbr; rw [← hxdef] at hbr
    have : 0 ≤ sh * x * k := mul_nonneg (mul_nonneg hsh0 hx.le) hk
    by_contra hh; have hh := lt_of_not_ge hh
    have : n0 * ((L + k) * (W + 1) - 1 * k * x) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  have hbr0 : brP cc W n0 L k 1 sh ≤ brP cc W n0 L k 0 sh := by
    unfold brP; rw [← hxdef]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n0) hxk]
  rcases (show τ ≤ m ∨ τ = m + 1 ∨ τ = m + 2 by omega) with h | rfl | rfl
  · -- τ ≤ m
    have eAm : Am n τ (m + 2) = (a + 1) * (b + 1) * Am n τ m + b := by
      rw [show m + 2 = m + 1 + 1 from rfl, Am_succ n τ (m + 1) (by omega), Ap_succ n τ m h]; ring
    have eAp : Ap n τ (m + 2) = (b + 1) * ((a + 1) * Ap n τ m + a) := by
      rw [show m + 2 = m + 1 + 1 from rfl, Ap_succ n τ (m + 1) (by omega), Am_succ n τ m h]
    set Pp := prI n (τ + 1) (m + 1) with hPp
    have eP : prI n (τ + 1) (m + 3) = (a + 1) * (b + 1) * Pp := by
      rw [show m + 3 = m + 2 + 1 from rfl, prI_succ n _ _ (by omega), show m + 2 = m + 1 + 1 from rfl,
        prI_succ n _ _ (by omega)]; ring
    have hPp1 : 1 ≤ Pp := prI_ge_one n h0 _ _
    have hApB := Ap_le_Am_Bp n hn τ m
    have hBp := Bp_ge n hn τ m
    have hQ := Qj_nonneg n m W hW τ (by omega)
    rw [Q_link n τ m h W] at hQ
    simp only [← ha, ← hb, ← hcc] at hQ
    have hγ : 4 ≤ (a + 1) * (b + 1) := by nlinarith
    have hS' : S ≤ L * ((a + 1) * (b + 1) * Am n τ m + b) +
        k * ((a + 1) * (b + 1) * (Am n τ m + 1 * Bp n τ m) + (b + 1) * a + sh * ((a + 1) * (b + 1) * Pp)) := by
      rw [eAm, eAp, eP] at hS
      have i1 : (a + 1) * Ap n τ m ≤ (a + 1) * (Am n τ m + Bp n τ m) := mul_le_mul_of_nonneg_left hApB (by linarith)
      have i2 : (b + 1) * ((a + 1) * Ap n τ m) ≤ (b + 1) * ((a + 1) * (Am n τ m + Bp n τ m)) :=
        mul_le_mul_of_nonneg_left i1 (by linarith)
      have i3 := mul_le_mul_of_nonneg_left i2 hk
      linarith
    refine dead_alg_pos cc W V L k S (Am n τ m) (Bp n τ m) ((a + 1) * (b + 1)) b ((b + 1) * a)
      (sh * ((a + 1) * (b + 1) * Pp)) 1 4 (brP cc W n0 L k 1 sh) (by linarith) hx hL hk (by linarith)
      (by rw [← hxdef] at hQ ⊢; linarith) hS' (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hcond) ?_ hcA
    -- the weight of the second chain
    unfold brP; rw [← hxdef]
    have q1 : (a + 1) * (b + 1) * (n0 * Pp) ≤ (a + 1) * (b + 1) * Bp n τ m :=
      mul_le_mul_of_nonneg_left hBp (by linarith)
    have q2 := mul_le_mul_of_nonneg_right q1 (by linarith : (0 : ℝ) ≤ (L + k) * (W + 1) - 1 * k * x)
    have hbr' : 0 ≤ n0 * ((L + k) * (W + 1) - 1 * k * x) - sh * x * k := by unfold brP at hbr; rwa [← hxdef] at hbr
    have q3 : 4 * (n0 * ((L + k) * (W + 1) - 1 * k * x) - sh * x * k) ≤
        (a + 1) * (b + 1) * Pp * (n0 * ((L + k) * (W + 1) - 1 * k * x) - sh * x * k) :=
      mul_le_mul_of_nonneg_right (by have := mul_le_mul hγ hPp1 (by norm_num) (by linarith); linarith) hbr'
    linarith
  · -- τ = m + 1
    have eAm : Am n (m + 1) (m + 2) = (b + 1) * sc n (m + 1) + b := by
      rw [show m + 2 = m + 1 + 1 from rfl, Am_succ n (m + 1) (m + 1) le_rfl, Ap_self]
    have eAp : Ap n (m + 1) (m + 2) = (b + 1) * sc n (m + 1) := by
      rw [show m + 2 = m + 1 + 1 from rfl, Ap_succ n (m + 1) (m + 1) le_rfl, Am_self]
    have eP : prI n (m + 1 + 1) (m + 3) = b + 1 := by
      rw [show m + 3 = m + 2 + 1 from rfl, prI_succ n _ _ (by omega), show m + 1 + 1 = m + 2 from rfl, prI_self]; ring
    have hQ := Qj_nonneg n m W hW (m + 1) (by omega)
    rw [Q_link1 n m W] at hQ
    simp only [← ha, ← hb, ← hcc] at hQ
    have hB := c_ge_n0' n hn (m + 1)
    rw [eAm, eAp, eP] at hS
    refine dead_alg_pos cc W V L k S (sc n (m + 1)) (a * c n (m + 1)) (b + 1) b 0 (sh * (b + 1)) 0 2
      (brP cc W n0 L k 0 sh) (by linarith) hx hL hk (by linarith)
      (by rw [← hxdef] at hQ ⊢; linarith) (by nlinarith) (by simp) ?_ hcB
    unfold brP; rw [← hxdef]
    have hbr' : 0 ≤ n0 * ((L + k) * (W + 1) - 0 * k * x) - sh * x * k := by
      have := le_trans hbr hbr0; unfold brP at this; rwa [← hxdef] at this
    have q1 := mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ b + 1)
    have hLz : 0 ≤ (L + k) * (W + 1) := mul_nonneg (by linarith) (by linarith)
    have q2 := mul_le_mul_of_nonneg_right q1 hLz
    have q3 : 2 * (n0 * ((L + k) * (W + 1) - 0 * k * x) - sh * x * k) ≤
        (b + 1) * (n0 * ((L + k) * (W + 1) - 0 * k * x) - sh * x * k) :=
      mul_le_mul_of_nonneg_right (by linarith) hbr'
    linarith
  · -- τ = m + 2
    have eAm : Am n (m + 2) (m + 2) = sc n (m + 2) := Am_self n _
    have eAp : Ap n (m + 2) (m + 2) = sc n (m + 2) := Ap_self n _
    have eP : prI n (m + 2 + 1) (m + 3) = 1 := prI_self n _
    have hQ := Qj_nonneg n m W hW (m + 2) (by omega)
    rw [Q_link2 n m W] at hQ
    simp only [← hb, ← hcc] at hQ
    have hB := c2_ge n hn m
    rw [eAm, eAp, eP] at hS
    refine dead_alg_pos cc W V L k S (sc n (m + 2)) (b * c n (m + 2)) 1 0 0 sh 0 2
      (brP cc W n0 L k 0 sh) (by linarith) hx hL hk le_rfl
      (by rw [← hxdef] at hQ ⊢; linarith) (by nlinarith) (by simp) ?_ hcB
    unfold brP; rw [← hxdef]
    have hLz : 0 ≤ (L + k) * (W + 1) := mul_nonneg (by linarith) (by linarith)
    have q2 := mul_le_mul_of_nonneg_right hB hLz
    have : 0 ≤ sh * x * k := mul_nonneg (mul_nonneg hsh0 hx.le) hk
    linarith

/-- **the dead value, second component of the opposite sign** -/
theorem dead_tau_neg (τ : ℕ) (hτ : τ ≤ m + 2) (L k V S : ℝ) (hL : 0 ≤ L) (hk : 0 ≤ k)
    (hcB : 0 ≤ coreP (n (m + 3)) W V L k 2 (brP (n (m + 3)) W (n 0) L k 0 0))
    (hS : S ≤ (L + k) * Am n τ (m + 2)) : (n (m + 3) + 1) * S ≤ V := by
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
  have hbrE : brP cc W n0 L k 0 0 = n0 * ((L + k) * (W + 1)) := by unfold brP; ring
  rcases (show τ ≤ m ∨ τ = m + 1 ∨ τ = m + 2 by omega) with h | rfl | rfl
  · have eAm : Am n τ (m + 2) = (a + 1) * (b + 1) * Am n τ m + b := by
      rw [show m + 2 = m + 1 + 1 from rfl, Am_succ n τ (m + 1) (by omega), Ap_succ n τ m h]; ring
    have hQ := Qj_nonneg n m W hW τ (by omega)
    rw [Q_link n τ m h W] at hQ
    simp only [← ha, ← hb, ← hcc] at hQ
    have hBp := Bp_ge n hn τ m
    have hPp1 : 1 ≤ prI n (τ + 1) (m + 1) := prI_ge_one n h0 _ _
    rw [eAm] at hS
    refine dead_alg_neg cc W V L k S (Am n τ m) (Bp n τ m) ((a + 1) * (b + 1)) b ((b + 1) * a) 2
      (brP cc W n0 L k 0 0) (by linarith) hx (by linarith) (by nlinarith) (by linarith)
      (by rw [← hxdef] at hQ ⊢; linarith) hS ?_ hcB
    rw [hbrE]
    have q0 : n0 ≤ Bp n τ m := by
      have := mul_le_mul_of_nonneg_left hPp1 (by linarith : (0 : ℝ) ≤ n0); linarith
    have hγ : 4 ≤ (a + 1) * (b + 1) := by nlinarith
    have q1 := mul_le_mul hγ q0 (by linarith) (by linarith)
    have q2 := mul_le_mul_of_nonneg_right (by linarith : 2 * n0 ≤ (a + 1) * (b + 1) * Bp n τ m) hLz
    linarith
  · have eAm : Am n (m + 1) (m + 2) = (b + 1) * sc n (m + 1) + b := by
      rw [show m + 2 = m + 1 + 1 from rfl, Am_succ n (m + 1) (m + 1) le_rfl, Ap_self]
    have hQ := Qj_nonneg n m W hW (m + 1) (by omega)
    rw [Q_link1 n m W] at hQ
    simp only [← ha, ← hb, ← hcc] at hQ
    have hB := c_ge_n0' n hn (m + 1)
    rw [eAm] at hS
    refine dead_alg_neg cc W V L k S (sc n (m + 1)) (a * c n (m + 1)) (b + 1) b 0 2
      (brP cc W n0 L k 0 0) (by linarith) hx (by linarith) le_rfl (by linarith)
      (by rw [← hxdef] at hQ ⊢; linarith) (by linarith) ?_ hcB
    rw [hbrE]
    have q1 : 2 * n0 ≤ (b + 1) * (a * c n (m + 1)) := by nlinarith
    nlinarith
  · have hQ := Qj_nonneg n m W hW (m + 2) (by omega)
    rw [Q_link2 n m W] at hQ
    simp only [← hb, ← hcc] at hQ
    have hB := c2_ge n hn m
    rw [Am_self] at hS
    refine dead_alg_neg cc W V L k S (sc n (m + 2)) (b * c n (m + 2)) 1 0 0 2
      (brP cc W n0 L k 0 0) (by linarith) hx (by linarith) le_rfl (by linarith)
      (by rw [← hxdef] at hQ ⊢; linarith) (by linarith) ?_ hcB
    rw [hbrE]; nlinarith

/-! ### the six start families (lead L, second component ±k of the measured U row) -/

/-- the W bound of the cores (Dom (n₀, 1, c, W)) -/
theorem core_hyp : 1 ≤ n (m + 3) ∧ 1 ≤ n 0 ∧ 2 * (n (m + 3) + 2) * (n 0 + 1) + n (m + 3) - 1 ≤ W := by
  obtain ⟨h1, -, h3, h4⟩ := dom_S139 n hn m W hW
  exact ⟨h3, h1, by linarith⟩

/-- family 17/18: lead W - n₀ + 1, second n₀ - 1 -/
theorem dead_17 (τ : ℕ) (hτ : τ ≤ m + 2) (S : ℝ)
    (hS : S ≤ (W - n 0 + 1) * Am n τ (m + 2) + (n 0 - 1) * Ap n τ (m + 2)) :
    (n (m + 3) + 1) * S ≤ (W + 1) * (W - n 0 + 1) - n (m + 3) * (n 0 - 1) := by
  obtain ⟨h1, h2, h3⟩ := core_hyp n hn m W hW
  have hW0 : n 0 ≤ W := by nlinarith
  exact dead_tau_pos n hn m W hW τ hτ _ _ _ S 0 (by linarith) (by linarith) le_rfl (br_17 _ _ _ h1 h2 h3)
    (core_17a _ _ _ h1 h2 h3) (core_17b _ _ _ h1 h2 h3) (by linarith)

/-- family 19/20: lead W - n₀ + 1, second n₀, the stop of the second coordinate moved by 1 -/
theorem dead_19 (τ : ℕ) (hτ : τ ≤ m + 2) (S : ℝ)
    (hS : S ≤ (W - n 0 + 1) * Am n τ (m + 2) + n 0 * (Ap n τ (m + 2) + prI n (τ + 1) (m + 3))) :
    (n (m + 3) + 1) * S ≤ (W + 1) * (W - n 0 + 1) - n (m + 3) * n 0 := by
  obtain ⟨h1, h2, h3⟩ := core_hyp n hn m W hW
  have hW0 : n 0 ≤ W := by nlinarith
  exact dead_tau_pos n hn m W hW τ hτ _ _ _ S 1 (by linarith) (by linarith) zero_le_one (br_19 _ _ _ h1 h2 h3)
    (core_19a _ _ _ h1 h2 h3) (core_19b _ _ _ h1 h2 h3) (by linarith)

/-- family 13–16: lead 1, second 0 -/
theorem dead_13 (τ : ℕ) (hτ : τ ≤ m + 2) (S : ℝ) (hS : S ≤ Am n τ (m + 2)) :
    (n (m + 3) + 1) * S ≤ W + 1 := by
  obtain ⟨h1, h2, h3⟩ := core_hyp n hn m W hW
  have := dead_tau_pos n hn m W hW τ hτ 1 0 ((W + 1) * 1 - n (m + 3) * 0) S 0 zero_le_one le_rfl le_rfl
    (br_13 _ _ _ h1 h2 h3) (core_13a _ _ _ h1 h2 h3) (core_13b _ _ _ h1 h2 h3) (by linarith)
  linarith

/-- family 21/22: lead W + n₀ + 1, second -(n₀ + 1) -/
theorem dead_21 (τ : ℕ) (hτ : τ ≤ m + 2) (S : ℝ) (hS : S ≤ (W + n 0 + 1 + (n 0 + 1)) * Am n τ (m + 2)) :
    (n (m + 3) + 1) * S ≤ (W + 1) * (W + n 0 + 1) + n (m + 3) * (n 0 + 1) := by
  obtain ⟨h1, h2, h3⟩ := core_hyp n hn m W hW
  exact dead_tau_neg n hn m W hW τ hτ _ _ _ S (by nlinarith) (by linarith) (core_21 _ _ _ h1 h2 h3) hS

/-- family 23/24: lead W + n₀ + 1, second -n₀ -/
theorem dead_23 (τ : ℕ) (hτ : τ ≤ m + 2) (S : ℝ) (hS : S ≤ (W + n 0 + 1 + n 0) * Am n τ (m + 2)) :
    (n (m + 3) + 1) * S ≤ (W + 1) * (W + n 0 + 1) + n (m + 3) * n 0 := by
  obtain ⟨h1, h2, h3⟩ := core_hyp n hn m W hW
  exact dead_tau_neg n hn m W hW τ hτ _ _ _ S (by nlinarith) (by linarith) (core_23 _ _ _ h1 h2 h3) hS

/-- family 27/28: lead W + 1, second -1 -/
theorem dead_27 (τ : ℕ) (hτ : τ ≤ m + 2) (S : ℝ) (hS : S ≤ (W + 1 + 1) * Am n τ (m + 2)) :
    (n (m + 3) + 1) * S ≤ (W + 1) * (W + 1) + n (m + 3) * 1 := by
  obtain ⟨h1, h2, h3⟩ := core_hyp n hn m W hW
  exact dead_tau_neg n hn m W hW τ hτ _ _ _ S (by nlinarith) zero_le_one (core_27 _ _ _ h1 h2 h3) hS

end

end EL.S139
