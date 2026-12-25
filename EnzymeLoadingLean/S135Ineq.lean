/-
  Phase 42: closed words that rise at 1 ≤ j ≤ L - 3, the size bounds, part 2.

  With X = X_j, Z = Z_j, M = Π_{j < u < L} (n_u + 1), c = n_L, the relative error X (Z + 1) / (W - X) or X (Z + 2) / (W - X) of a rise at tier j
  grows by the factor M up to the cut L - 1.  It fits into the slack of every threshold form:
    `slack_chain`:  (c + 1) M X (Z + 1) ≤ Bp τ (L-1) (W - X)        for every tier τ ≤ L - 1,
    `slack_glob`:   c M X (Z + 2) ≤ (W - c (X_{L-1} + ε_{L-1})) (W - X),
    `slack_stop`:   the same for the error of a stop after the rise.
  Only β₀, the main last form and (for n₁ = 1, τ = 1) β₁ are used (`K_bound`).  The sizes are integers: n = 1 or n ≥ 2.
-/
import EnzymeLoadingLean.S135Sums

namespace EL.S135
open Finset EL EL.Path EL.S92 EL.S139

/-! ### the real inequalities -/

theorem K_c2 (X Z M c u W : ℝ) (hX : 0 ≤ X) (hZ : 2 ≤ Z) (hXZ : X ≤ 3 * Z) (hM : 4 ≤ M) (hc : 2 ≤ c) (hu : 3 ≤ u)
    (hW : c * (X * M) + 2 * Z ≤ W + 1) : u * ((c + 1) * M * X) ≤ (2 * u - 1) * (W - X) := by
  have h1 := mul_le_mul_of_nonneg_left hW (by linarith : (0 : ℝ) ≤ 2 * u - 1)
  have a1 : 0 ≤ u * (c - 1) - c := by nlinarith
  have a2 := mul_nonneg (mul_nonneg hX (by linarith : (0 : ℝ) ≤ M - 4)) a1
  have a3 := mul_nonneg (mul_nonneg hX (by linarith : (0 : ℝ) ≤ u - 1)) (by linarith : (0 : ℝ) ≤ c - 2)
  have a4 := mul_nonneg hX (by linarith : (0 : ℝ) ≤ u - 3)
  have a5 : 5 * (2 * Z - 1) ≤ (2 * u - 1) * (2 * Z - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

theorem K_c1 (P O E M s W n0 n1 : ℝ) (h0 : n0 = 1 ∨ 2 ≤ n0) (h1 : 1 ≤ n1) (hP : 2 ≤ P) (hE : 0 ≤ E) (hOE : O + E = P - 1)
    (hq : P ≤ 2 * (n1 + 1) * (E + 1)) (hM : 4 ≤ M) (hs : 5 ≤ s)
    (hW : (3 * n0 + 1) * P * M - 1 + s ≤ W + 1) :
    ((n1 + 1) * n0 + 1) * (2 * M * ((n0 + 1) * P + O)) ≤ (2 * ((n1 + 1) * n0 + 1) - 1) * (W - ((n0 + 1) * P + O)) := by
  obtain rfl : O = P - 1 - E := by linarith
  rcases h0 with rfl | h0
  · have t1 := mul_nonneg (by linarith : (0 : ℝ) ≤ M - 4) (mul_nonneg (by linarith : (0 : ℝ) ≤ n1) (by linarith : (0 : ℝ) ≤ P))
    have t2 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ M - 4) (by linarith : (0 : ℝ) ≤ n1 + 2))
      (by linarith : (0 : ℝ) ≤ E + 1)
    have t3 := mul_le_mul_of_nonneg_left hW (by linarith : (0 : ℝ) ≤ 2 * n1 + 3)
    have t4 := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ 2 * n1 + 3)
    -- (2 n₁ - 9) P + (10 n₁ + 19) (E + 1) ≥ 0
    have t5 : 0 ≤ (2 * n1 - 9) * P + (10 * n1 + 19) * (E + 1) := by
      have k1 := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ 10 * n1 + 19)
      have k2 : 0 ≤ P * (4 * n1 ^ 2 - 4 * n1 + 1) := mul_nonneg (by linarith) (by nlinarith [sq_nonneg (2 * n1 - 1)])
      have k3 : 0 ≤ 2 * (n1 + 1) * ((2 * n1 - 9) * P + (10 * n1 + 19) * (E + 1)) := by nlinarith
      exact (mul_nonneg_iff_of_pos_left (by linarith)).1 k3
    nlinarith
  · set u := (n1 + 1) * n0 + 1 with hu
    have hu5 : 5 ≤ u := by rw [hu]; nlinarith
    have hP0 : (0 : ℝ) ≤ P := by linarith
    have hX : (n0 + 1) * P + (P - 1 - E) ≤ (n0 + 2) * P := by linarith
    have t3 := mul_le_mul_of_nonneg_left hW (by linarith : (0 : ℝ) ≤ 2 * u - 1)
    have t4 := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ 2 * u - 1)
    have t6 := mul_le_mul_of_nonneg_left hX (by nlinarith : (0 : ℝ) ≤ u * (2 * M) + (2 * u - 1))
    have k1 : 0 ≤ 2 * u * (2 * n0 - 1) - 3 * n0 - 1 := by nlinarith
    have k2 : 0 ≤ u * (14 * n0 - 12) - 11 * n0 - 2 := by nlinarith
    have t7 := mul_nonneg (mul_nonneg hP0 (by linarith : (0 : ℝ) ≤ M - 4)) k1
    have t8 := mul_nonneg hP0 k2
    nlinarith

theorem beta1_alg (a f q s o C : ℝ) (ha : 0 ≤ a) (hf : 0 ≤ f) (hq : 0 ≤ q) (hs : 0 ≤ s) (ho : 0 ≤ o) (hC : 0 ≤ C)
    (M X Z1 Am B : ℝ) (hM : M = 4 + s + o) (hX : X = 2 * (a + 3) * (1 + f + q) - (1 + f))
    (hZ : Z1 = 2 * (a + 1) * (1 + f + q) + (1 + f))
    (h : (Am = (a + 3) * (1 + f + q) * M + f * M + (1 + s) ∧ B = (a + 1) * (1 + f + q) * M + q * M + (2 + o)) ∨
      (Am = (a + 3) * (1 + f + q) * M + q * M + (1 + s) ∧ B = (a + 1) * (1 + f + q) * M + f * M + (2 + o)))
    (W : ℝ) (hW : (C + 2) * Am + B ≤ W + 1) : (C + 2) * M * (X * Z1) ≤ B * (W - X) := by
  have hB : 0 ≤ B := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> (rw [hM]; positivity)
  have h1 := mul_le_mul_of_nonneg_left hW hB
  suffices h2 : 0 ≤ C * (B * Am - M * X * Z1) + (2 * (B * Am - M * X * Z1) + B * (B - 1 - X)) by nlinarith
  rcases h with ⟨hA, hB'⟩ | ⟨hA, hB'⟩ <;>
  · have e1 : 0 ≤ B * Am - M * X * Z1 := by
      rw [hA, hB', hM, hX, hZ]; ring_nf; positivity
    have e2 : 0 ≤ 2 * (B * Am - M * X * Z1) + B * (B - 1 - X) := by
      rw [hA, hB', hM, hX, hZ]; ring_nf; positivity
    have := mul_nonneg hC e1; linarith

/-! ### the bounds at the cut j -/

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u)
include hn

theorem n0' : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]

/-- Z grows: Z_t ≥ (n₁ + 1) n₀ for t ≥ 1, and ≥ 2 (n₁ + 1) n₀ + 1 for t ≥ 2 -/
theorem Z_step (t : ℕ) : 2 * ZT n t ≤ ZT n (t + 1) := by
  have := (XZ_bounds n hn t).2.2.1
  rw [ZT_succ]; have := hn (t + 1); split_ifs <;> nlinarith
theorem Z_one : ZT n 1 = (n 1 + 1) * n 0 := by
  rw [show 1 = 0 + 1 from rfl, ZT_succ, (XZ_init n).2.2]; simp
theorem Z_ge1 (j : ℕ) (h : 1 ≤ j) : (n 1 + 1) * n 0 ≤ ZT n j := by
  induction j, h using Nat.le_induction with
  | base => rw [Z_one n hn]
  | succ j _ ih => have := Z_step n hn j; have := (XZ_bounds n hn j).2.2.1; linarith
theorem Z_ge2 (j : ℕ) (h : 2 ≤ j) : 2 * ((n 1 + 1) * n 0) + 1 ≤ ZT n j := by
  induction j, h using Nat.le_induction with
  | base =>
    have h1 := hn 0; have h2 := hn 1; have h3 := hn 2
    have : ZT n 2 = (n 2 + 1) * ((n 1 + 1) * n 0) + n 2 := by
      rw [show 2 = 1 + 1 from rfl, ZT_succ, if_pos (by decide), Z_one n hn]
    rw [this]; have : 0 ≤ (n 1 + 1) * n 0 := by nlinarith
    nlinarith
  | succ j _ ih => have := Z_step n hn j; have := (XZ_bounds n hn j).2.2.1; linarith

/-- X_t ≤ 3 Z_t -/
theorem X_le3Z (t : ℕ) : XT n t ≤ 3 * ZT n t := by
  have eX : XT n t = (n 0 + 1) * prI n 1 (t + 1) + WSI n (oddW n) 1 (t + 1) := by
    have h := XT_split n 0 t (by omega); rw [(XZ_init n).2.1] at h; exact h
  have eZ : ZT n t = n 0 * prI n 1 (t + 1) + WSI n (evenW n) 1 (t + 1) := by
    have h := ZT_split n 0 t (by omega); rw [(XZ_init n).2.2] at h; exact h
  have hOE := odd_even n 1 (t + 1) (by omega)
  have hE := even0 n hn 1 (t + 1)
  have hp := prI_ge_one n (n0' n hn) 1 (t + 1)
  rw [eX, eZ]; nlinarith [hn 0]

/-- c does not decrease -/
theorem c_mono (a b : ℕ) (h : a ≤ b) : c n a ≤ c n b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have h1 := (cd_bounds n hn b).1; have h2 := hn b
    rw [c_succ]
    rcases Nat.even_or_odd b with he | ho
    · rw [Even.neg_one_pow he]; nlinarith
    · rw [Odd.neg_one_pow ho]; nlinarith

/-- the tail of the even weights: E + 1 ≥ P / (2 (n₁ + 1)) -/
theorem E_tail (j : ℕ) (h : 1 ≤ j) :
    prI n 1 (j + 1) ≤ 2 * (n 1 + 1) * (WSI n (evenW n) 1 (j + 1) + 1) := by
  have h0 := n0' n hn
  have e1 : prI n 1 (j + 1) = (n 1 + 1) * prI n 2 (j + 1) := by
    rw [prI_split' n 1 2 (j + 1) (by omega) (by omega), show (2 : ℕ) = 1 + 1 from rfl, prI_succ n _ _ le_rfl, prI_self]; ring
  have e2 : WSI n (evenW n) 1 (j + 1) = WSI n (evenW n) 2 (j + 1) := by
    rw [WSI_split n _ 1 2 (j + 1) (by omega) (by omega), show (2 : ℕ) = 1 + 1 from rfl, WSI_succ n _ _ _ le_rfl, WSI_empty]
    simp [evenW]
  rw [e1, e2]
  have h2 : prI n 2 (j + 1) ≤ 2 * (WSI n (evenW n) 2 (j + 1) + 1) := by
    rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | hj
    · rw [show 1 + 1 = 2 from rfl, prI_self, WSI_empty]; norm_num
    · rw [prI_split' n 2 3 (j + 1) (by omega) (by omega), WSI_split n _ 2 3 (j + 1) (by omega) (by omega)]
      have e3 : prI n 2 3 = n 2 + 1 := by rw [show (3 : ℕ) = 2 + 1 from rfl, prI_succ n _ _ le_rfl, prI_self]; ring
      have e4 : WSI n (evenW n) 2 3 = n 2 := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, WSI_succ n _ _ _ le_rfl, WSI_empty]; simp [evenW]
      rw [e3, e4]
      have := even0 n hn 3 (j + 1); have := prI_ge_one n h0 3 (j + 1); have := hn 2; nlinarith
  have := hn 1
  nlinarith

variable (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (hint : ∀ u, n u = 1 ∨ 2 ≤ n u) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m)

theorem M_ge4 (hjm : j ≤ m) : 4 ≤ prI n (j + 1) (m + 3) := by
  have h0 := n0' n hn
  rw [show m + 3 = m + 1 + 1 + 1 from rfl, prI_succ n _ _ (by omega), prI_succ n _ _ (by omega)]
  have := prI_ge_one n h0 (j + 1) (m + 1); have h1 := hn (m + 1); have h2 := hn (m + 1 + 1)
  have : 4 ≤ (n (m + 1 + 1) + 1) * (n (m + 1) + 1) := by nlinarith
  nlinarith

/-- the last tiers of the two sums at the cut L - 1 -/
theorem tails (a : ℕ) (ha : a ≤ m + 1) :
    1 ≤ WSI n (sameW n (m + 2)) a (m + 3) ∧ 2 ≤ WSI n (othW n (m + 2)) a (m + 3) := by
  have h0 := n0' n hn
  have p0 : ∀ f, (f = sameW n (m + 2) ∨ f = othW n (m + 2)) → 0 ≤ WSI n f a (m + 1) := by
    intro f hf; apply WSI_nonneg n h0; intro j
    rcases hf with rfl | rfl
    · rw [sameW_eq]; split_ifs <;> simp [h0 j]
    · rw [othW_eq]; split_ifs <;> simp [h0 j]
  have h1 := hn (m + 1); have h2 := hn (m + 2)
  have a1 := p0 _ (Or.inl rfl); have a2 := p0 _ (Or.inr rfl)
  constructor
  · rw [show m + 3 = m + 1 + 1 + 1 from rfl, WSI_succ n _ _ _ (by omega), WSI_succ n _ _ _ (by omega), sameW_eq, sameW_eq,
      if_neg (by omega), if_pos (by omega)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n (m + 1 + 1) + 1) (mul_nonneg (by linarith : (0 : ℝ) ≤ n (m + 1) + 1) a1)]
  · rw [show m + 3 = m + 1 + 1 + 1 from rfl, WSI_succ n _ _ _ (by omega), WSI_succ n _ _ _ (by omega), othW_eq, othW_eq,
      if_neg (by omega), if_pos (by omega)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n (m + 1 + 1) + 1) (mul_nonneg (by linarith : (0 : ℝ) ≤ n (m + 1) + 1) a2)]

include hW

/-- W + 1 ≥ (n_L + 1) Am + Bp -/
theorem W_AB (τ : ℕ) (hτ : τ ≤ m + 2) : (n (m + 3) + 1) * Am n τ (m + 2) + Bp n τ (m + 2) ≤ W + 1 := by
  rw [← beta_AB n (m + 2) τ hτ]; exact beta_le_W n hn m W hW τ (by omega)

include hjm

/-- W + 1 ≥ c X_j M + 2 Z_j -/
theorem W_F : n (m + 3) * (XT n j * prI n (j + 1) (m + 3)) + 2 * ZT n j ≤ W + 1 := by
  have h1 := (F_bound n hn m W hW).1
  have h2 := XT_mono n hn j (m + 2) (by omega)
  have h3 : 2 * ZT n j ≤ ZT n (m + 1) := by
    have a := Z_step n hn j
    have b := ZT_mono n hn (j + 1) (m + 1) (by omega)
    have := prI_ge_one n (n0' n hn) (j + 1 + 1) (m + 1 + 1)
    have := (XZ_bounds n hn (j + 1)).2.2.1; nlinarith
  have h4 := (eps_bounds (m + 2)).1
  have := mul_le_mul_of_nonneg_left (by linarith : XT n j * prI n (j + 1) (m + 2 + 1) ≤ XT n (m + 2) + eps (m + 2))
    (n0' n hn (m + 3))
  linarith

end

/-- the slack of tier 1 when n₁ = 1: the form β₁ -/
theorem slack_one (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (j : ℕ) (hj1 : 1 ≤ j)
    (hjm : j ≤ m) (h1 : n 1 = 1) : (n (m + 3) + 1) * prI n (j + 1) (m + 3) * (XT n j * (ZT n j + 1)) ≤
    Bp n 1 (m + 2) * (W - XT n j) := by
  have hAB := W_AB n hn m W hW 1 (by omega)
  have hcd : c n 1 = n 0 ∧ d n 1 = 1 := by
    have : d n 1 = 1 := by simp [d]
    refine ⟨?_, this⟩
    unfold c Pi; rw [this, show (1 : ℕ) = 0 + 1 from rfl, prI_succ n _ _ le_rfl, prI_self]; ring
  obtain ⟨t1, t2⟩ := tails n hn m (j + 1) (by omega)
  have hso := same_oth n (m + 2) (j + 1) (m + 3) (by omega)
  have hOE := odd_even n (1 + 1) (j + 1) (by omega)
  have hO := odd0 n hn (1 + 1) (j + 1); have hE := even0 n hn (1 + 1) (j + 1)
  have eX := XT_split n 1 j hj1
  have eZ := ZT_split n 1 j hj1
  have hXc := XT_cd n 1
  have hZc := ZT_cd n 1
  have e1 : eps 1 = 0 := by simp [eps]
  have eP : prI n (1 + 1) (m + 3) = prI n (1 + 1) (j + 1) * prI n (j + 1) (m + 3) := prI_split' n _ _ _ (by omega) (by omega)
  have sS := WSI_split n (sameW n (m + 2)) (1 + 1) (j + 1) (m + 3) (by omega) (by omega)
  have sO := WSI_split n (othW n (m + 2)) (1 + 1) (j + 1) (m + 3) (by omega) (by omega)
  rw [hcd.1, hcd.2, h1, e1] at hXc; rw [hcd.1, h1, e1] at hZc
  have eZ1 : ZT n 1 = 2 * n 0 := by linarith
  rw [hXc] at eX; rw [eZ1] at eZ
  have eA : Am n 1 (m + 2) = 1 * (n 0 + 2 * 1) * (prI n (1 + 1) (j + 1) * prI n (j + 1) (m + 3)) +
      (WSI n (sameW n (m + 2)) (1 + 1) (j + 1) * prI n (j + 1) (m + 3) + WSI n (sameW n (m + 2)) (j + 1) (m + 3)) := by
    rw [← sS, ← eP]; unfold Am sc; rw [hcd.1, hcd.2, h1]
  have eB : Bp n 1 (m + 2) = 1 * n 0 * (prI n (1 + 1) (j + 1) * prI n (j + 1) (m + 3)) +
      (WSI n (othW n (m + 2)) (1 + 1) (j + 1) * prI n (j + 1) (m + 3) + WSI n (othW n (m + 2)) (j + 1) (m + 3)) := by
    rw [← sO, ← eP]; unfold Bp; rw [hcd.1, h1]
  have hp' : prI n (1 + 1) (j + 1) = 1 + WSI n (evenW n) (1 + 1) (j + 1) + WSI n (oddW n) (1 + 1) (j + 1) := by linarith
  have hc := hn (m + 3); have h00 := hn 0
  have key := beta1_alg (n 0 - 1) (WSI n (evenW n) (1 + 1) (j + 1)) (WSI n (oddW n) (1 + 1) (j + 1))
    (WSI n (sameW n (m + 2)) (j + 1) (m + 3) - 1) (WSI n (othW n (m + 2)) (j + 1) (m + 3) - 2) (n (m + 3) - 1)
    (by linarith) hE hO (by linarith) (by linarith) (by linarith) (prI n (j + 1) (m + 3)) (XT n j) (ZT n j + 1)
    (Am n 1 (m + 2)) (Bp n 1 (m + 2)) (by linarith) (by rw [eX, hp']; ring) (by rw [eZ, hp']; ring)
    (by
      rcases so_cases n hn (m + 2) with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩
      · left; exact ⟨by rw [eA, hp', e1]; ring, by rw [eB, hp', e2]; ring⟩
      · right; exact ⟨by rw [eA, hp', e1]; ring, by rw [eB, hp', e2]; ring⟩) W (by linarith)
  linarith

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (hint : ∀ u, n u = 1 ∨ 2 ≤ n u)
  (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m)
include hn hW hjm hint hj1

/-- **the bound of W - X_j**: (2 u - 1)(W - X) ≥ u (c + 1) M X, u = (n₁ + 1) n₀ + 1 -/
theorem K_bound : ((n 1 + 1) * n 0 + 1) * ((n (m + 3) + 1) * prI n (j + 1) (m + 3) * XT n j) ≤
    (2 * ((n 1 + 1) * n 0 + 1) - 1) * (W - XT n j) := by
  have h0 := n0' n hn
  have hM := M_ge4 n hn m j hjm
  have a0 := hn 0; have a1 := hn 1
  have hP1 : 2 ≤ prI n 1 (j + 1) := by
    rw [prI_split' n 1 2 (j + 1) (by omega) (by omega), show prI n 1 2 = n 1 + 1 by
      rw [show (2 : ℕ) = 1 + 1 from rfl, prI_succ n _ _ le_rfl, prI_self]; ring]
    have := prI_ge_one n h0 2 (j + 1); nlinarith
  have eX : XT n j = (n 0 + 1) * prI n 1 (j + 1) + WSI n (oddW n) 1 (j + 1) := by
    have h := XT_split n 0 j (by omega); rw [(XZ_init n).2.1] at h; exact h
  have eZ : ZT n j = n 0 * prI n 1 (j + 1) + WSI n (evenW n) 1 (j + 1) := by
    have h := ZT_split n 0 j (by omega); rw [(XZ_init n).2.2] at h; exact h
  have hOE := odd_even n 1 (j + 1) (by omega)
  have hE := even0 n hn 1 (j + 1); have hO := odd0 n hn 1 (j + 1)
  rcases hint (m + 3) with h | h
  · -- n_L = 1: the form of tier 0
    have hs0 := (tails n hn m 1 (by omega)).1
    have hs : 5 ≤ WSI n (sameW n (m + 2)) 1 (m + 3) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have p0 : 0 ≤ WSI n (sameW n (k + 1 + 2)) 1 (k + 1) := by
        apply WSI_nonneg n h0; intro j; rw [sameW_eq]; split_ifs <;> simp [h0 j]
      rw [show k + 1 + 3 = k + 1 + 1 + 1 + 1 from rfl, WSI_succ n _ _ _ (by omega), WSI_succ n _ _ _ (by omega),
        WSI_succ n _ _ _ (by omega), sameW_eq, sameW_eq, sameW_eq, if_pos (by omega), if_neg (by omega), if_pos (by omega)]
      have b1 := hn (k + 1); have b2 := hn (k + 1 + 1); have b3 := hn (k + 1 + 1 + 1)
      have c1 : 1 ≤ (n (k + 1) + 1) * WSI n (sameW n (k + 1 + 2)) 1 (k + 1) + n (k + 1) := by nlinarith
      have c2 : 2 ≤ (n (k + 1 + 1) + 1) * ((n (k + 1) + 1) * WSI n (sameW n (k + 1 + 2)) 1 (k + 1) + n (k + 1)) := by nlinarith
      nlinarith
    have hso := same_oth n (m + 2) 1 (m + 3) (by omega)
    have hAB := W_AB n hn m W hW 0 (by omega)
    have hc0 : c n 0 = 1 ∧ d n 0 = 0 := by simp [c, d, Pi, prI_self]
    have ePM : prI n 1 (m + 3) = prI n 1 (j + 1) * prI n (j + 1) (m + 3) := prI_split' n 1 (j + 1) (m + 3) (by omega) (by omega)
    unfold Am Bp sc at hAB
    rw [show m + 2 + 1 = m + 3 from rfl, zero_add, h, hc0.1, hc0.2] at hAB
    rw [h, eX, show ((1 : ℝ) + 1) = 2 by norm_num]
    refine K_c1 _ _ _ _ (WSI n (sameW n (m + 2)) 1 (m + 3)) W _ _ (hint 0) a1 hP1 hE hOE
      (E_tail n hn j hj1) hM hs ?_
    rw [ePM] at hso hAB
    linarith
  · refine K_c2 _ (ZT n j) _ _ _ W (by linarith [(XZ_bounds n hn j).2.2.2.2.2]) ?_ ?_ hM h (by nlinarith) (W_F n hn m W hW j hjm)
    · have := Z_ge1 n hn j hj1; nlinarith
    · rw [eX, eZ]; nlinarith

/-- V = W - X_j is > 0, and 2 V ≥ (c + 1) M X -/
theorem V_pos : 0 < W - XT n j ∧ (n (m + 3) + 1) * prI n (j + 1) (m + 3) * XT n j ≤ 2 * (W - XT n j) := by
  have hK := K_bound n hn m W hW hint j hj1 hjm
  have hX := (XZ_bounds n hn j).2.2.2.2.2
  have hM := M_ge4 n hn m j hjm
  have hc := hn (m + 3); have a0 := hn 0; have a1 := hn 1
  have hu : 3 ≤ (n 1 + 1) * n 0 + 1 := by nlinarith
  set u := (n 1 + 1) * n 0 + 1; set X := XT n j; set M := prI n (j + 1) (m + 3); set cc := n (m + 3)
  have hL : 0 < (cc + 1) * M * X := by positivity
  have h1 : 0 < (2 * u - 1) * (W - X) := lt_of_lt_of_le (mul_pos (by linarith) hL) hK
  have hV : 0 < W - X := (mul_pos_iff_of_pos_left (by linarith)).1 h1
  refine ⟨hV, le_of_mul_le_mul_left (?_ : u * _ ≤ u * _) (by linarith)⟩
  nlinarith

/-- **the slack of the global bound** -/
theorem slack_glob : n (m + 3) * prI n (j + 1) (m + 3) * (XT n j * (ZT n j + 2)) ≤
    (W - n (m + 3) * (XT n (m + 2) + eps (m + 2))) * (W - XT n j) := by
  obtain ⟨h1, h1'⟩ := F_bound n hn m W hW
  have h2 := W_F n hn m W hW j hjm
  have hM := M_ge4 n hn m j hjm
  have hX := (XZ_bounds n hn j).2.2.2.2.2
  have hXZ := X_le3Z n hn j
  have hZ : 2 ≤ ZT n j := by have := Z_ge1 n hn j hj1; have := hn 0; have := hn 1; nlinarith
  have hc := hn (m + 3)
  obtain ⟨hV, -⟩ := V_pos n hn m W hW hint j hj1 hjm
  have mono : ∀ t, j ≤ t → 2 * ZT n j ≤ ZT n (t + 1) := by
    intro t ht
    have a := Z_step n hn t
    have b := ZT_mono n hn j t ht
    have := prI_ge_one n (n0' n hn) (j + 1) (t + 1); nlinarith
  -- W + 1 ≥ c (X_{L-1} + ε) + ζ with ζ = 4 Z + 2 (j = 1) or ζ = 2 Z (Z ≥ 5)
  have h3 : ∃ ζ : ℝ, n (m + 3) * (XT n (m + 2) + eps (m + 2)) + ζ ≤ W + 1 ∧
      (ζ = 4 * ZT n j + 2 ∨ (ζ = 2 * ZT n j ∧ 5 ≤ ZT n j)) := by
    rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | h
    · refine ⟨_, ?_, Or.inl rfl⟩
      have b2 : 2 * ZT n 1 + 1 ≤ ZT n 2 := by
        have e : ZT n 2 = (n 2 + 1) * ZT n 1 + n 2 := by have := ZT_succ n 1; rwa [if_pos (by decide)] at this
        rw [e]; have := hn 2; nlinarith
      have b3 := Z_step n hn 2
      have up : ∀ t, 3 ≤ t → ZT n 3 ≤ ZT n t := by
        intro t ht
        have b := ZT_mono n hn 3 t ht
        have := prI_ge_one n (n0' n hn) (3 + 1) (t + 1); have := (XZ_bounds n hn 3).2.2.1; nlinarith
      rcases Nat.even_or_odd m with he | ho
      · have := up (m + 1) (by rcases he with ⟨k, rfl⟩; omega)
        rw [show 2 + 1 = 3 from rfl] at b3; linarith
      · have := up (m + 2) (by omega); have := h1' ho
        rw [show 2 + 1 = 3 from rfl] at b3; linarith
    · refine ⟨_, by linarith [mono m hjm], Or.inr ⟨rfl, ?_⟩⟩
      have := Z_ge2 n hn j h; have := hn 0; have := hn 1; nlinarith
  obtain ⟨ζ, hζ, hcase⟩ := h3
  set X := XT n j; set Z := ZT n j; set M := prI n (j + 1) (m + 3); set cc := n (m + 3)
  have k1 : 4 * X ≤ cc * (X * M) := by
    have : X * 4 ≤ X * M := mul_le_mul_of_nonneg_left hM (by linarith)
    nlinarith
  have e1 : (ζ - 1) * (cc * (X * M) + 2 * Z - 1 - X) ≤ (W - cc * (XT n (m + 2) + eps (m + 2))) * (W - X) :=
    mul_le_mul (by linarith) (by linarith) (by nlinarith) (by rcases hcase with h | ⟨h, -⟩ <;> linarith)
  have hx0 : (0 : ℝ) ≤ X := by linarith
  rcases hcase with rfl | ⟨rfl, h5⟩
  · have e2 := mul_le_mul_of_nonneg_right k1 (by linarith : (0 : ℝ) ≤ 3 * Z - 1)
    have e3 := mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ Z - 2)
    nlinarith
  · have e2 := mul_le_mul_of_nonneg_right k1 (by linarith : (0 : ℝ) ≤ Z - 3)
    have e3 := mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ Z - 5)
    nlinarith

/-- the slack of a stop tier from a lower bound of Bp -/
theorem slack_of (B : ℝ) (hB : (2 * ((n 1 + 1) * n 0 + 1) - 1) * (ZT n j + 1) ≤ ((n 1 + 1) * n 0 + 1) * B) :
    (n (m + 3) + 1) * prI n (j + 1) (m + 3) * (XT n j * (ZT n j + 1)) ≤ B * (W - XT n j) := by
  have hK := K_bound n hn m W hW hint j hj1 hjm
  have hu : 0 < (n 1 + 1) * n 0 + 1 := by have := hn 0; have := hn 1; nlinarith
  have hX := (XZ_bounds n hn j).2.2.2.2.2
  have hZ := (XZ_bounds n hn j).2.2.1
  have hM := M_ge4 n hn m j hjm
  have hc := hn (m + 3)
  set u := (n 1 + 1) * n 0 + 1; set X := XT n j; set Z := ZT n j; set M := prI n (j + 1) (m + 3); set cc := n (m + 3)
  have hL : 0 ≤ (cc + 1) * M * X := by positivity
  have hu1 : 1 ≤ u := by have := hn 0; have := hn 1; show 1 ≤ (n 1 + 1) * n 0 + 1; nlinarith
  have hV : 0 ≤ W - X := by
    have : 0 ≤ (2 * u - 1) * (W - X) := le_trans (mul_nonneg hu.le hL) hK
    exact (mul_nonneg_iff_of_pos_left (by linarith)).1 this
  have e1 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ Z + 1)
  have e2 := mul_le_mul_of_nonneg_right hB hV
  refine le_of_mul_le_mul_left (?_ : u * _ ≤ u * _) hu
  nlinarith

/-- **the slack of every stop tier** -/
theorem slack_chain (τ : ℕ) (hτ : τ ≤ m + 2) : (n (m + 3) + 1) * prI n (j + 1) (m + 3) * (XT n j * (ZT n j + 1)) ≤
    Bp n τ (m + 2) * (W - XT n j) := by
  have h0 := n0' n hn
  have a0 := hn 0; have a1 := hn 1
  have hu3 : 3 ≤ (n 1 + 1) * n 0 + 1 := by nlinarith
  have hoth : ∀ a, 0 ≤ WSI n (othW n (m + 2)) a (m + 3) := fun a => by
    apply WSI_nonneg n h0; intro j; rw [othW_eq]; split_ifs <;> simp [h0 j]
  have hM := M_ge4 n hn m j hjm
  have hc1 := (cd_bounds n hn τ).1
  have hnτ := hn τ
  have hZ1 := Z_ge1 n hn j hj1
  by_cases hle : τ ≤ j
  · have eP : prI n (τ + 1) (m + 3) = prI n (τ + 1) (j + 1) * prI n (j + 1) (m + 3) :=
      prI_split' n _ _ _ (by omega) (by omega)
    have hp := prI_ge_one n h0 (τ + 1) (j + 1)
    have eZ := ZT_split n τ j hle
    have hZc := ZT_cd n τ
    have hOE := odd_even n (τ + 1) (j + 1) (by omega)
    have hO := odd0 n hn (τ + 1) (j + 1); have hE := even0 n hn (τ + 1) (j + 1)
    have hB : 4 * (n τ * c n τ * prI n (τ + 1) (j + 1)) ≤ Bp n τ (m + 2) := by
      unfold Bp; rw [show m + 2 + 1 = m + 3 from rfl, eP]
      have := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ n τ * c n τ * prI n (τ + 1) (j + 1))
      linarith [hoth (τ + 1)]
    -- Z_j + 1 ≤ ((n + 1) c + 1 - ε) p
    have hZp : ZT n j + 1 ≤ ((n τ + 1) * c n τ + (1 - eps τ)) * prI n (τ + 1) (j + 1) := by
      rw [eZ, ← hZc]; nlinarith
    set p := prI n (τ + 1) (j + 1)
    set u := (n 1 + 1) * n 0 + 1 with hu
    by_cases hτ1 : n 1 = 1 ∧ τ = 1
    · obtain ⟨h1, rfl⟩ := hτ1; exact slack_one n hn m W hW j hj1 hjm h1
    · refine slack_of n hn m W hW hint j hj1 hjm _ ?_
      have hu0 : 0 ≤ 2 * u - 1 := by linarith
      refine le_trans (mul_le_mul_of_nonneg_left hZp hu0) (le_trans ?_ (mul_le_mul_of_nonneg_left hB (by linarith)))
      suffices h : (2 * u - 1) * ((n τ + 1) * c n τ + (1 - eps τ)) ≤ 4 * u * (n τ * c n τ) by nlinarith
      rcases Nat.even_or_odd τ with he | ho
      · have : eps τ = 1 := by simp [eps, he]
        rw [this]
        have k1 : (n τ + 1) * c n τ ≤ 2 * (n τ * c n τ) := by nlinarith
        have k2 : 0 ≤ n τ * c n τ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left k1 hu0]
      · have : eps τ = 0 := by simp [eps, Nat.not_even_iff_odd.2 ho]
        rw [this]
        rcases hint τ with h1 | h2
        · -- n = 1, τ ≥ 3: c ≥ u
          have hτ3 : 2 ≤ τ := by
            rcases (show τ = 1 ∨ 2 ≤ τ by rcases ho with ⟨k, rfl⟩; omega) with rfl | h
            · exact absurd ⟨h1, rfl⟩ hτ1
            · exact h
          have hc2 : c n 2 = u := by
            have hd1 : d n 1 = 1 := by simp [d]
            have : c n 1 = n 0 := by
              unfold c Pi; rw [hd1, show (1 : ℕ) = 0 + 1 from rfl, prI_succ n _ _ le_rfl, prI_self]; ring
            rw [show (2 : ℕ) = 1 + 1 from rfl, c_succ, this]; rw [hu]; norm_num
          have := c_mono n hn 2 τ hτ3
          rw [h1]; nlinarith
        · have k1 : (n τ + 1) * c n τ + 1 ≤ 2 * (n τ * c n τ) := by nlinarith
          have k2 : 0 ≤ n τ * c n τ := by positivity
          nlinarith [mul_le_mul_of_nonneg_left k1 hu0]
  · refine slack_of n hn m W hW hint j hj1 hjm _ ?_
    set u := (n 1 + 1) * n 0 + 1 with hu
    have hBc : c n τ * prI n (τ + 1) (m + 3) ≤ Bp n τ (m + 2) := by
      unfold Bp; rw [show m + 2 + 1 = m + 3 from rfl]
      have hpr := prI_ge_one n h0 (τ + 1) (m + 3)
      have : 0 ≤ (n τ - 1) * (c n τ * prI n (τ + 1) (m + 3)) := mul_nonneg (by linarith) (by positivity)
      linarith [hoth (τ + 1)]
    have hcj := c_next n j
    have hej := eps_bounds j
    rcases (show τ = j + 1 ∨ j + 2 ≤ τ by omega) with rfl | h2
    · have hpr : 2 ≤ prI n (j + 1 + 1) (m + 3) := by
        rw [show m + 3 = m + 2 + 1 from rfl, prI_succ n _ _ (by omega)]
        have := prI_ge_one n h0 (j + 1 + 1) (m + 2); have := hn (m + 2); nlinarith
      have hB2 : 2 * (ZT n j + (1 - eps j)) ≤ Bp n (j + 1) (m + 2) := by rw [← hcj]; nlinarith
      rcases Nat.even_or_odd j with he | ho
      · have := Z_ge2 n hn j (by rcases he with ⟨k, rfl⟩; omega)
        have e : eps j = 1 := by simp [eps, he]
        rw [e] at hB2; nlinarith
      · have e : eps j = 0 := by simp [eps, Nat.not_even_iff_odd.2 ho]
        rw [e] at hB2; nlinarith
    · have hc2 : 2 * ZT n j + 1 ≤ c n (j + 2) := by
        have hnj := hn (j + 1)
        rw [show j + 2 = j + 1 + 1 from rfl, c_succ, hcj]
        have hZ0 := (XZ_bounds n hn j).2.2.1
        rcases Nat.even_or_odd j with he | ho
        · have e : eps j = 1 := by simp [eps, he]
          rw [e, Odd.neg_one_pow he.add_one]; nlinarith
        · have e : eps j = 0 := by simp [eps, Nat.not_even_iff_odd.2 ho]
          rw [e, Even.neg_one_pow ho.add_one]; nlinarith
      have hc3 := c_mono n hn (j + 2) τ h2
      have hpr := prI_ge_one n h0 (τ + 1) (m + 3)
      have : 2 * ZT n j + 1 ≤ Bp n τ (m + 2) := by nlinarith
      nlinarith

/-- **the slack of a stop at a tier after the rise**: the error n_τ θ + 2 ρ, θ = X (Z + 2) Π / V, ρ = X / V -/
theorem slack_stop (t : ℕ) (hjt : j ≤ t) (ht : t ≤ m + 1) : (n (m + 3) + 1) * prI n (t + 1 + 1) (m + 3) *
    (XT n j * (n (t + 1) * ((ZT n j + 2) * prI n (j + 1) (t + 1)) + 2)) ≤ Bp n (t + 1) (m + 2) * (W - XT n j) := by
  have h0 := n0' n hn
  obtain ⟨hV, hK⟩ := V_pos n hn m W hW hint j hj1 hjm
  have eM : prI n (j + 1) (m + 3) = prI n (j + 1) (t + 1) * (n (t + 1) + 1) * prI n (t + 1 + 1) (m + 3) := by
    rw [prI_split' n (j + 1) (t + 1 + 1) (m + 3) (by omega) (by omega), prI_succ n _ _ (by omega)]
  rw [eM] at hK
  have hoth : 0 ≤ WSI n (othW n (m + 2)) (t + 1 + 1) (m + 3) := by
    apply WSI_nonneg n h0; intro j; rw [othW_eq]; split_ifs <;> simp [h0 j]
  have hB : n (t + 1) * c n (t + 1) * prI n (t + 1 + 1) (m + 3) ≤ Bp n (t + 1) (m + 2) := by
    unfold Bp; rw [show m + 2 + 1 = m + 3 from rfl]; linarith
  have hX := (XZ_bounds n hn j).2.2.2.2.2
  have hZ : 2 ≤ ZT n j := by have := Z_ge1 n hn j hj1; have := hn 0; have := hn 1; nlinarith
  have hx := hn (t + 1); have hcc := hn (m + 3)
  have hp := prI_ge_one n h0 (j + 1) (t + 1)
  have hq := prI_ge_one n h0 (t + 1 + 1) (m + 3)
  have hcj := c_next n j
  -- 2 (x (Z + 2) p + 2) ≤ B p (x + 1)
  have key : 2 * (n (t + 1) * ((ZT n j + 2) * prI n (j + 1) (t + 1)) + 2) ≤
      Bp n (t + 1) (m + 2) * (prI n (j + 1) (t + 1) * (n (t + 1) + 1)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (by positivity))
    rcases (show t = j ∨ j + 1 ≤ t by omega) with rfl | h
    · rw [prI_self]
      have hq2 : 2 ≤ prI n (t + 1 + 1) (m + 3) := by
        rw [show m + 3 = m + 2 + 1 from rfl, prI_succ n _ _ (by omega)]
        have := prI_ge_one n h0 (t + 1 + 1) (m + 2); have := hn (m + 2); nlinarith
      have hc : 2 * ZT n t + 0 ≤ 2 * c n (t + 1) ∧ ZT n t + 4 ≤ 2 * c n (t + 1) := by
        rw [hcj]
        rcases Nat.even_or_odd t with he | ho
        · have e : eps t = 1 := by simp [eps, he]
          have := Z_ge2 n hn t (by rcases he with ⟨k, rfl⟩; omega); have := hn 0; have := hn 1
          rw [e]; constructor <;> nlinarith
        · have e : eps t = 0 := by simp [eps, Nat.not_even_iff_odd.2 ho]
          rw [e]; constructor <;> linarith
      have hc0 : 0 ≤ c n (t + 1) := by linarith
      set x := n (t + 1); set C := c n (t + 1); set q := prI n (t + 1 + 1) (m + 3); set Z := ZT n t
      have a1 : x * C * 2 ≤ x * C * q := mul_le_mul_of_nonneg_left hq2 (by positivity)
      have a2 := mul_le_mul_of_nonneg_right a1 (by linarith : (0 : ℝ) ≤ 1 * (x + 1))
      have a3 : x * (Z + 4) ≤ x * (2 * C) := mul_le_mul_of_nonneg_left hc.2 (by linarith)
      have a4 : 0 ≤ (x - 1) * (x * C) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    · have hc2 : 2 * ZT n j + 1 ≤ c n (j + 2) := by
        have hnj := hn (j + 1)
        rw [show j + 2 = j + 1 + 1 from rfl, c_succ, hcj]
        rcases Nat.even_or_odd j with he | ho
        · have e : eps j = 1 := by simp [eps, he]
          rw [e, Odd.neg_one_pow he.add_one]; nlinarith
        · have e : eps j = 0 := by simp [eps, Nat.not_even_iff_odd.2 ho]
          rw [e, Even.neg_one_pow ho.add_one]; nlinarith
      have hc3 := c_mono n hn (j + 2) (t + 1) (by omega)
      have hp2 : 2 ≤ prI n (j + 1) (t + 1) := by
        rw [prI_succ n _ _ h]; have := prI_ge_one n h0 (j + 1) t; have := hn t; nlinarith
      have hC : 2 * ZT n j + 1 ≤ c n (t + 1) := by linarith
      set x := n (t + 1); set C := c n (t + 1); set q := prI n (t + 1 + 1) (m + 3); set Z := ZT n j
      set p := prI n (j + 1) (t + 1)
      have a0 : 0 ≤ C := by linarith
      have a1 : x * C * 1 ≤ x * C * q := mul_le_mul_of_nonneg_left hq (by positivity)
      have a2 := mul_le_mul_of_nonneg_right a1 (by positivity : (0 : ℝ) ≤ p * (x + 1))
      have a3 : (2 * Z + 1) * (x * p * 2) ≤ C * (x * p * (x + 1)) :=
        mul_le_mul hC (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity) a0
      have a4 : 2 ≤ x * p := by nlinarith
      have a5 : 2 * 2 ≤ x * p * (2 * Z - 2) := mul_le_mul a4 (by linarith) (by norm_num) (by linarith)
      nlinarith
  set x := n (t + 1); set q := prI n (t + 1 + 1) (m + 3); set Z := ZT n j; set p := prI n (j + 1) (t + 1)
  set X := XT n j; set B := Bp n (t + 1) (m + 2); set cc := n (m + 3)
  have hB0 : 0 ≤ B := by
    have := (cd_bounds n hn (t + 1)).1
    exact le_trans (by positivity) hB
  have e1 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ (cc + 1) * q * X)
  have e2 := mul_le_mul_of_nonneg_left hK hB0
  nlinarith

end

end EL.S135
