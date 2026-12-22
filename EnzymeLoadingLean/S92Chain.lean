/-
  Phase 31: the chain coefficients of the dead words (Proposition S92, notes/COUPLED.md §4 and the route of the paper,
  Proposition 109) and their link with the rule forms of Theorem 25.

  For a stop tier τ ≤ t (the top non-carrier letter of a dead word), with the cut at t:
    sc τ = n_τ (c_τ + 2 d_τ)                       (stop coefficient; = n_τ (X_{τ-1} + [τ odd]) for τ ≥ 1, = n_0 at τ = 0)
    Am τ t = sc τ · pr(τ+1..t) + Σ_{τ<j≤t, j ≡ t} n_j pr(j+1..t)   (direction -w at the cut)
    Ap τ t = sc τ · pr(τ+1..t) + Σ_{τ<j≤t, j ≢ t} n_j pr(j+1..t)   (direction +w)
  with Am τ (t+1) = (n_{t+1} + 1) Ap τ t + n_{t+1}, Ap τ (t+1) = (n_{t+1} + 1) Am τ t (`Am_succ`, `Ap_succ`).
  Link with Theorem 25 (L = m + 3, a, b, c = n_{m+1}, n_{m+2}, n_{m+3}, τ ≤ m):
    δ_τ = b + (b + 1) a + (a + 1)(b + 1)(Am τ m + Bp τ m),  β_τ = δ_τ + b c + (a + 1)(b + 1) c Am τ m,
  Bp τ m = n_τ c_τ pr(τ+1..m) + Σ_{τ<j≤m, j ≢ m} n_j pr(j+1..m) ≥ 0, hence (`Q_link`)
    Q(β_τ, δ_τ, W) = z² - b x - (b + 1)((a + 1)(A x + B z) + a z),  z = W + 1, x = (c + 1)(W + 2) - 1.
-/
import EnzymeLoadingLean.H1S59

namespace EL.S92
open Finset EL.Path

variable (n : ℕ → ℝ)

def sameW (t : ℕ) : ℕ → ℝ := if Even t then evenW n else oddW n
def othW (t : ℕ) : ℕ → ℝ := if Even t then oddW n else evenW n

theorem sameW_eq (t j : ℕ) : sameW n t j = if j % 2 = t % 2 then n j else 0 := by
  unfold sameW evenW oddW
  rcases Nat.even_or_odd t with ht | ht <;> rcases Nat.even_or_odd j with hj | hj <;>
    simp_all [Nat.even_iff, Nat.odd_iff] <;> omega

theorem othW_eq (t j : ℕ) : othW n t j = if j % 2 = t % 2 then 0 else n j := by
  unfold othW evenW oddW
  rcases Nat.even_or_odd t with ht | ht <;> rcases Nat.even_or_odd j with hj | hj <;>
    simp_all [Nat.even_iff, Nat.odd_iff] <;> omega

theorem same_oth (t : ℕ) : (fun j => sameW n t j + othW n t j) = n := by
  funext j; rw [sameW_eq, othW_eq]; split_ifs <;> ring

theorem sameW_succ (t : ℕ) : sameW n (t + 1) = othW n t := by
  funext j; rw [sameW_eq, othW_eq]; by_cases h : j % 2 = t % 2
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h]

theorem othW_succ (t : ℕ) : othW n (t + 1) = sameW n t := by
  funext j; rw [sameW_eq, othW_eq]; by_cases h : j % 2 = t % 2
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h]

theorem othW_next (t : ℕ) : othW n t (t + 1) = n (t + 1) := by rw [othW_eq, if_neg (by omega)]
theorem sameW_next (t : ℕ) : sameW n t (t + 1) = 0 := by rw [sameW_eq, if_neg (by omega)]

/-- the stop coefficient -/
def sc (τ : ℕ) : ℝ := n τ * (c n τ + 2 * d n τ)
def Am (τ t : ℕ) : ℝ := sc n τ * prI n (τ + 1) (t + 1) + WSI n (sameW n t) (τ + 1) (t + 1)
def Ap (τ t : ℕ) : ℝ := sc n τ * prI n (τ + 1) (t + 1) + WSI n (othW n t) (τ + 1) (t + 1)
def Bp (τ t : ℕ) : ℝ := n τ * c n τ * prI n (τ + 1) (t + 1) + WSI n (othW n t) (τ + 1) (t + 1)

theorem Am_self (τ : ℕ) : Am n τ τ = sc n τ := by simp [Am, prI_self, WSI_empty]
theorem Ap_self (τ : ℕ) : Ap n τ τ = sc n τ := by simp [Ap, prI_self, WSI_empty]

theorem Am_succ (τ t : ℕ) (h : τ ≤ t) : Am n τ (t + 1) = (n (t + 1) + 1) * Ap n τ t + n (t + 1) := by
  unfold Am Ap
  rw [sameW_succ, prI_succ n (τ + 1) (t + 1) (by omega), WSI_succ n _ (τ + 1) (t + 1) (by omega), othW_next]; ring

theorem Ap_succ (τ t : ℕ) (h : τ ≤ t) : Ap n τ (t + 1) = (n (t + 1) + 1) * Am n τ t := by
  unfold Am Ap
  rw [othW_succ, prI_succ n (τ + 1) (t + 1) (by omega), WSI_succ n _ (τ + 1) (t + 1) (by omega), sameW_next]; ring

theorem d_succ_eq (t : ℕ) : d n (t + 1) = WSI n (oddW n) 0 (t + 1) + (if Even t then 1 else 0) := by
  induction t with
  | zero => simp [d, WSI, oddW, prI_self]
  | succ t ih =>
    rw [d, ih, WSI_succ n _ 0 (t + 1) (by omega)]
    unfold oddW
    rcases Nat.even_or_odd t with h | h
    · have h1 : Odd (t + 1) := Even.add_one h
      have h2 : ¬ Even (t + 1) := Nat.not_even_iff_odd.2 h1
      simp only [h, h1, h2, if_true, if_false, pow_succ, Even.neg_one_pow h]; ring
    · have h1 : Even (t + 1) := Odd.add_one h
      have h2 : ¬ Odd (t + 1) := Nat.not_odd_iff_even.2 h1
      have h3 : ¬ Even t := Nat.not_even_iff_odd.2 h
      simp only [h3, h1, h2, if_true, if_false, pow_succ, Odd.neg_one_pow h]; ring

/-- the stop coefficient at τ = t + 1 is n_{t+1} (X_t + [t even]) -/
theorem sc_stop (t : ℕ) : sc n (t + 1) = n (t + 1) * (XT n t + if Even t then 1 else 0) := by
  unfold sc c XT PiT Pi; rw [d_succ_eq]; ring

theorem sc_zero : sc n 0 = n 0 := by simp [sc, c, d, Pi, prI_self]

theorem sc_ge (hn : ∀ u, 1 ≤ n u) (τ : ℕ) : 1 ≤ sc n τ := by
  have h1 := (cd_bounds n hn τ).1
  have h2 := d_nonneg n hn τ
  have h3 := hn τ
  unfold sc; nlinarith

theorem Am_ge (hn : ∀ u, 1 ≤ n u) (τ t : ℕ) : 1 ≤ Am n τ t := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have h1 := sc_ge n hn τ
  have h2 := prI_ge_one n h0 (τ + 1) (t + 1)
  have h3 : 0 ≤ WSI n (sameW n t) (τ + 1) (t + 1) :=
    WSI_nonneg n h0 _ (fun j => by rw [sameW_eq]; split_ifs <;> linarith [h0 j]) _ _
  unfold Am; nlinarith

theorem Ap_ge (hn : ∀ u, 1 ≤ n u) (τ t : ℕ) : 1 ≤ Ap n τ t := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have h1 := sc_ge n hn τ
  have h2 := prI_ge_one n h0 (τ + 1) (t + 1)
  have h3 : 0 ≤ WSI n (othW n t) (τ + 1) (t + 1) :=
    WSI_nonneg n h0 _ (fun j => by rw [othW_eq]; split_ifs <;> linarith [h0 j]) _ _
  unfold Ap; nlinarith

theorem Bp_nonneg (hn : ∀ u, 1 ≤ n u) (τ t : ℕ) : 0 ≤ Bp n τ t := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have h1 := (cd_bounds n hn τ).1
  have h2 := prI_ge_one n h0 (τ + 1) (t + 1)
  have h3 : 0 ≤ WSI n (othW n t) (τ + 1) (t + 1) :=
    WSI_nonneg n h0 _ (fun j => by rw [othW_eq]; split_ifs <;> linarith [h0 j]) _ _
  have h4 := h0 τ
  unfold Bp; have : 0 ≤ n τ * c n τ := mul_nonneg h4 (by linarith)
  nlinarith

/-! ### link with the rule forms of Theorem 25 (L = m + 3) -/

theorem Am_add_Bp (τ m : ℕ) (hτ : τ ≤ m) :
    Am n τ m + Bp n τ m = 2 * n τ * Pi n τ * prI n (τ + 1) (m + 1) + (prI n (τ + 1) (m + 1) - 1) := by
  have ht := prI_telescope n (τ + 1) (m + 1) (by omega)
  have hw : WSI n (sameW n m) (τ + 1) (m + 1) + WSI n (othW n m) (τ + 1) (m + 1) = WSI n n (τ + 1) (m + 1) := by
    rw [← WSI_add, same_oth]
  unfold Am Bp sc c; rw [ht]; linarith

theorem delta_link (τ m : ℕ) (hτ : τ ≤ m) :
    delta n (m + 3) τ = n (m + 2) + (n (m + 2) + 1) * n (m + 1) +
      (n (m + 1) + 1) * (n (m + 2) + 1) * (Am n τ m + Bp n τ m) := by
  rw [Am_add_Bp n τ m hτ]
  unfold delta M
  rw [show m + 3 = m + 2 + 1 by omega, prI_succ n _ (m + 2) (by omega), prI_succ n _ (m + 1) (by omega)]
  ring

theorem beta_link (τ m : ℕ) (hτ : τ ≤ m) :
    beta n (m + 3) τ = delta n (m + 3) τ + n (m + 2) * n (m + 3) +
      (n (m + 1) + 1) * (n (m + 2) + 1) * n (m + 3) * Am n τ m := by
  rw [delta_link n τ m hτ]
  set Λ := prI n (τ + 1) (m + 1) with hΛ
  have hP : ∀ j, j ≤ m + 1 → P n (m + 3) j = prI n j (m + 1) * (n (m + 1) + 1) * (n (m + 2) + 1) * (n (m + 3) + 1) := by
    intro j hj; unfold P
    rw [show m + 3 + 1 = m + 3 + 1 by rfl, prI_succ n j (m + 3) (by omega), prI_succ n j (m + 2) (by omega),
      prI_succ n j (m + 1) (by omega)]
  have hM : ∀ j, j ≤ m → M n (m + 3) j = prI n (j + 1) (m + 1) * (n (m + 1) + 1) * (n (m + 2) + 1) := by
    intro j hj; unfold M
    rw [show m + 3 = m + 2 + 1 by omega, prI_succ n (j + 1) (m + 2) (by omega), prI_succ n (j + 1) (m + 1) (by omega)]
  have hsum : ∑ j ∈ Ico (τ + 1) (m + 3), n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j) =
      (n (m + 1) + 1) * (n (m + 2) + 1) * (WSI n n (τ + 1) (m + 1) + n (m + 3) * WSI n (sameW n m) (τ + 1) (m + 1)) +
        n (m + 1) * (n (m + 2) + 1) + n (m + 2) * (n (m + 3) + 1) := by
    rw [show m + 3 = m + 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
    rw [if_neg (by omega), if_pos (by omega)]
    have e1 : M n (m + 2 + 1) (m + 1) = n (m + 2) + 1 := by
      unfold M; rw [show m + 2 + 1 = m + 2 + 1 by rfl, prI_succ n (m + 1 + 1) (m + 2) (by omega), prI_self]; ring
    have e2 : P n (m + 2 + 1) (m + 2 + 1) = n (m + 3) + 1 := by
      unfold P; rw [prI_succ n (m + 2 + 1) (m + 2 + 1) (by omega), prI_self]; ring
    rw [e1, e2]
    have hinner : ∑ j ∈ Ico (τ + 1) (m + 1), n j * (if j % 2 = (m + 2 + 1 - 1) % 2 then P n (m + 2 + 1) (j + 1)
        else M n (m + 2 + 1) j) = (n (m + 1) + 1) * (n (m + 2) + 1) *
        (WSI n n (τ + 1) (m + 1) + n (m + 3) * WSI n (sameW n m) (τ + 1) (m + 1)) := by
      unfold WSI; rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j < m + 1 := (Finset.mem_Ico.1 hj).2
      rw [sameW_eq, show m + 2 + 1 = m + 3 by omega, show m + 3 - 1 = m + 2 by omega]
      by_cases hp : j % 2 = (m + 2) % 2
      · rw [if_pos hp, if_pos (by omega), hP (j + 1) (by omega)]; ring
      · rw [if_neg hp, if_neg (by omega), hM j (by omega)]; ring
    rw [hinner]
  have ht := prI_telescope n (τ + 1) (m + 1) (by omega)
  unfold beta
  rw [hsum, hP (τ + 1) (by omega), hM τ hτ, Am_add_Bp n τ m hτ]
  unfold Am sc c
  rw [← hΛ] at ht ⊢
  rw [ht]; ring

/-- **Q in the chain variables** (the quadratic of Proposition 109) -/
theorem Q_link (τ m : ℕ) (hτ : τ ≤ m) (W : ℝ) :
    Q (beta n (m + 3) τ) (delta n (m + 3) τ) W = (W + 1) ^ 2 - n (m + 2) * ((n (m + 3) + 1) * (W + 2) - 1) -
      (n (m + 2) + 1) * ((n (m + 1) + 1) * (Am n τ m * ((n (m + 3) + 1) * (W + 2) - 1) + Bp n τ m * (W + 1)) +
        n (m + 1) * (W + 1)) := by
  rw [Q, beta_link n τ m hτ, delta_link n τ m hτ]; ring

end EL.S92
