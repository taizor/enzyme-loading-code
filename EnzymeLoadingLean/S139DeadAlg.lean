/-
  Phase 36: the dead case of the special last generators 175, 181, 247, 255 of Proposition S139 (the algebra).

  For a special last the value of a pair whose KP row is zero at the cut is V + (c + 1) · (± kp of one U row), with
  the lead L and the second component k of that U row and V = (W + c + 1) L (lasts 175, 255) or
  V = (W + 1) L - c σ k (lasts 181, 247, σ the sign of the second component).  The chain bound of the dead words
  (stop tier τ) gives -(± kp) ≤ S with
      S ≤ L (γ A + β₀) + k (γ (A + θ B) + η + e)       (σ = +1),      S ≤ (L + k) (γ A + β₀)      (σ = -1),
  where (γ, β₀, η, θ) are the chain factors of the last two middle tiers, A the stop value, B the second chain and e
  the shift of a stop by a zero source row.  The Theorem 25 quadratic Q at τ reads
      Q = z² - β₀ x - γ (A x + B z) - η z ≥ 0,     x = (c + 1)(W + 2) - 1,  z = W + 1,
  and one identity (`dead_alg_pos`, `dead_alg_neg`) eliminates A: the value is ≥ 0 as soon as the core
      x V - (c + 1)(L + k) z² + (c + 1) G br ≥ 0,    br = n₀ ((L + k) z - θ k x) - [shift] x k
  holds, with G = 4 (τ ≤ m) or G = 2 (τ = m + 1, m + 2) from B ≥ n₀ · (product).  The cores are nine polynomials in
  c - 1, n₀ - 1 and W - (2 (c + 2)(n₀ + 1) + c - 1) with nonnegative coefficients (`core_*`, `positivity`).
-/
import Mathlib

namespace EL.S139

/-- the core of the dead bound -/
def coreP {α : Type*} [CommRing α] (c W V L k G br : α) : α := ((c + 1) * (W + 2) - 1) * V - (c + 1) * (L + k) * (W + 1) ^ 2 + (c + 1) * G * br

/-- the bracket of the second chain (θ = 1: the second component uses B, shift: a stop moved by a zero row) -/
def brP {α : Type*} [CommRing α] (c W n0 L k θ sh : α) : α := n0 * ((L + k) * (W + 1) - θ * k * ((c + 1) * (W + 2) - 1)) - sh * ((c + 1) * (W + 2) - 1) * k

/-- **the elimination of the stop value, second component of the sign of the lead** -/
theorem dead_alg_pos (c W V L k S A B γ β0 η e θ G br : ℝ) (hc : 0 ≤ c) (hx : 0 < (c + 1) * (W + 2) - 1)
    (hL : 0 ≤ L) (hk : 0 ≤ k) (hβ : 0 ≤ β0)
    (hQ : 0 ≤ (W + 1) ^ 2 - β0 * ((c + 1) * (W + 2) - 1) - γ * (A * ((c + 1) * (W + 2) - 1) + B * (W + 1)) -
      η * (W + 1))
    (hS : S ≤ L * (γ * A + β0) + k * (γ * (A + θ * B) + η + e))
    (hη : 0 ≤ η * ((L + k) * (W + 1) - k * ((c + 1) * (W + 2) - 1)))
    (hB : G * br ≤ γ * B * ((L + k) * (W + 1) - θ * k * ((c + 1) * (W + 2) - 1)) - ((c + 1) * (W + 2) - 1) * k * e)
    (hcore : 0 ≤ coreP c W V L k G br) : (c + 1) * S ≤ V := by
  set x := (c + 1) * (W + 2) - 1 with hxdef
  have hc1 : 0 ≤ c + 1 := by linarith
  have e1 : x * (V - (c + 1) * S) = coreP c W V L k G br - (c + 1) * G * br +
      (c + 1) * x * (L * (γ * A + β0) + k * (γ * (A + θ * B) + η + e) - S) +
      (c + 1) * (L + k) * ((W + 1) ^ 2 - β0 * x - γ * (A * x + B * (W + 1)) - η * (W + 1)) + (c + 1) * k * β0 * x +
      (c + 1) * (η * ((L + k) * (W + 1) - k * x)) +
      (c + 1) * (γ * B * ((L + k) * (W + 1) - θ * k * x) - x * k * e) := by
    rw [hxdef]; unfold coreP; ring
  have t1 : 0 ≤ (c + 1) * x * (L * (γ * A + β0) + k * (γ * (A + θ * B) + η + e) - S) :=
    mul_nonneg (mul_nonneg hc1 hx.le) (by linarith)
  have t2 : 0 ≤ (c + 1) * (L + k) * ((W + 1) ^ 2 - β0 * x - γ * (A * x + B * (W + 1)) - η * (W + 1)) :=
    mul_nonneg (mul_nonneg hc1 (by linarith)) hQ
  have t3 : 0 ≤ (c + 1) * k * β0 * x := mul_nonneg (mul_nonneg (mul_nonneg hc1 hk) hβ) hx.le
  have t4 : 0 ≤ (c + 1) * (η * ((L + k) * (W + 1) - k * x)) := mul_nonneg hc1 hη
  have t5 : (c + 1) * (G * br) ≤ (c + 1) * (γ * B * ((L + k) * (W + 1) - θ * k * x) - x * k * e) :=
    mul_le_mul_of_nonneg_left (by rw [hxdef]; linarith) hc1
  have h : 0 ≤ x * (V - (c + 1) * S) := by rw [e1]; nlinarith
  have := (mul_nonneg_iff_of_pos_left hx).1 h
  linarith

/-- **the elimination of the stop value, second component of the opposite sign** -/
theorem dead_alg_neg (c W V L k S A B γ β0 η G br : ℝ) (hc : 0 ≤ c) (hx : 0 < (c + 1) * (W + 2) - 1)
    (hLk : 0 ≤ L + k) (hη : 0 ≤ η) (hW : 0 ≤ W + 1)
    (hQ : 0 ≤ (W + 1) ^ 2 - β0 * ((c + 1) * (W + 2) - 1) - γ * (A * ((c + 1) * (W + 2) - 1) + B * (W + 1)) -
      η * (W + 1))
    (hS : S ≤ (L + k) * (γ * A + β0)) (hB : G * br ≤ γ * B * ((L + k) * (W + 1)))
    (hcore : 0 ≤ coreP c W V L k G br) : (c + 1) * S ≤ V := by
  set x := (c + 1) * (W + 2) - 1 with hxdef
  have hc1 : 0 ≤ c + 1 := by linarith
  have e1 : x * (V - (c + 1) * S) = coreP c W V L k G br - (c + 1) * G * br +
      (c + 1) * x * ((L + k) * (γ * A + β0) - S) +
      (c + 1) * (L + k) * ((W + 1) ^ 2 - β0 * x - γ * (A * x + B * (W + 1)) - η * (W + 1)) +
      (c + 1) * (γ * B * ((L + k) * (W + 1))) + (c + 1) * ((L + k) * η * (W + 1)) := by
    rw [hxdef]; unfold coreP; ring
  have t1 : 0 ≤ (c + 1) * x * ((L + k) * (γ * A + β0) - S) := mul_nonneg (mul_nonneg hc1 hx.le) (by linarith)
  have t2 : 0 ≤ (c + 1) * (L + k) * ((W + 1) ^ 2 - β0 * x - γ * (A * x + B * (W + 1)) - η * (W + 1)) :=
    mul_nonneg (mul_nonneg hc1 hLk) hQ
  have t4 : 0 ≤ (c + 1) * ((L + k) * η * (W + 1)) := mul_nonneg hc1 (mul_nonneg (mul_nonneg hLk hη) hW)
  have t5 : (c + 1) * (G * br) ≤ (c + 1) * (γ * B * ((L + k) * (W + 1))) := mul_le_mul_of_nonneg_left hB hc1
  have h : 0 ≤ x * (V - (c + 1) * S) := by rw [e1]; nlinarith
  have := (mul_nonneg_iff_of_pos_left hx).1 h
  linarith

/-! ### the cores (nine polynomials with nonnegative coefficients) -/

/-- the substitution c = 1 + c', n₀ = 1 + n', W = 2 (c + 2)(n₀ + 1) + c - 1 + w -/
theorem subst3 (c n0 W : ℝ) (hc : 1 ≤ c) (hn : 1 ≤ n0) (hW : 2 * (c + 2) * (n0 + 1) + c - 1 ≤ W) :
    ∃ c' n' w : ℝ, 0 ≤ c' ∧ 0 ≤ n' ∧ 0 ≤ w ∧ c = 1 + c' ∧ n0 = 1 + n' ∧
      W = 2 * (1 + c' + 2) * (1 + n' + 1) + (1 + c') - 1 + w :=
  ⟨c - 1, n0 - 1, W - (2 * (c + 2) * (n0 + 1) + c - 1), by linarith, by linarith, by linarith, by ring, by ring,
    by ring⟩

set_option hygiene false in
macro "core_tac" : tactic => `(tactic| (
  obtain ⟨c', n', w, hc', hn', hw, rfl, rfl, rfl⟩ := subst3 c n0 W hc hn hW
  simp only [coreP, brP]; ring_nf; positivity))

section
variable (c n0 W : ℝ) (hc : 1 ≤ c) (hn : 1 ≤ n0) (hW : 2 * (c + 2) * (n0 + 1) + c - 1 ≤ W)
include hc hn hW

/-- start family 17/18 (lead W - n₀ + 1, second n₀ - 1), τ ≤ m -/
theorem core_17a : 0 ≤ coreP c W ((W + 1) * (W - n0 + 1) - c * (n0 - 1)) (W - n0 + 1) (n0 - 1) 4
    (brP c W n0 (W - n0 + 1) (n0 - 1) 1 0) := by core_tac
/-- start family 17/18, τ = m + 1, m + 2 -/
theorem core_17b : 0 ≤ coreP c W ((W + 1) * (W - n0 + 1) - c * (n0 - 1)) (W - n0 + 1) (n0 - 1) 2
    (brP c W n0 (W - n0 + 1) (n0 - 1) 0 0) := by core_tac
/-- start family 19/20 (lead W - n₀ + 1, second n₀, shifted stop), τ ≤ m -/
theorem core_19a : 0 ≤ coreP c W ((W + 1) * (W - n0 + 1) - c * n0) (W - n0 + 1) n0 4
    (brP c W n0 (W - n0 + 1) n0 1 1) := by core_tac
theorem core_19b : 0 ≤ coreP c W ((W + 1) * (W - n0 + 1) - c * n0) (W - n0 + 1) n0 2
    (brP c W n0 (W - n0 + 1) n0 0 1) := by core_tac
/-- start family 13–16 (lead 1, second 0) -/
theorem core_13a : 0 ≤ coreP c W ((W + 1) * 1 - c * 0) 1 0 4 (brP c W n0 1 0 1 0) := by core_tac
theorem core_13b : 0 ≤ coreP c W ((W + 1) * 1 - c * 0) 1 0 2 (brP c W n0 1 0 0 0) := by core_tac
/-- start family 21/22 (lead W + n₀ + 1, second -(n₀ + 1)) -/
theorem core_21 : 0 ≤ coreP c W ((W + 1) * (W + n0 + 1) + c * (n0 + 1)) (W + n0 + 1) (n0 + 1) 2
    (brP c W n0 (W + n0 + 1) (n0 + 1) 0 0) := by core_tac
/-- start family 23/24 (lead W + n₀ + 1, second -n₀) -/
theorem core_23 : 0 ≤ coreP c W ((W + 1) * (W + n0 + 1) + c * n0) (W + n0 + 1) n0 2
    (brP c W n0 (W + n0 + 1) n0 0 0) := by core_tac
/-- start family 27/28 (lead W + 1, second -1) -/
theorem core_27 : 0 ≤ coreP c W ((W + 1) * (W + 1) + c * 1) (W + 1) 1 2 (brP c W n0 (W + 1) 1 0 0) := by core_tac
/-- the brackets of the families with a second component of the sign of the lead -/
theorem br_17 : 0 ≤ brP c W n0 (W - n0 + 1) (n0 - 1) 1 0 := by core_tac
theorem br_19 : 0 ≤ brP c W n0 (W - n0 + 1) n0 1 1 := by core_tac
theorem br_13 : 0 ≤ brP c W n0 1 0 1 0 := by core_tac

end

end EL.S139
