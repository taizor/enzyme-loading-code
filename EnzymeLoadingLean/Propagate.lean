/-
  **the propagation of the conservation laws** (second half of the short proof of the safe side of Theorem 25).

  The laws are K, P and one per tier.  Suppose the vector x z (x > 0) satisfies all of them, every complex has
  z = s + z_E with s between the extremes lo t, hi t of its tier, and every enzyme has loading ≤ 1/W.  Let C be a set of laws with
    (M)  every tier with lo ≤ 0 ≤ hi is in C;
    (E)  a tier of one sign is in C if an enzyme in C of the opposite sign has |z_E| ≥ (the least |z| of the tier);
    (S)  an enzyme is in C if a tier in C on which it acts reaches -(W + 1) z_E.
  Then C contains every law (`propagate`).  Proof: add the laws outside C, each with its sign; every term is ≥ 0.
-/
import Mathlib

set_option Elab.async false

namespace EL.Propag
open Finset

/-- a tier of n rungs is less than n steps wide -/
theorem path_lt (z : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (S : ℝ) (hS : 0 < S) (h : ∀ i < n, |z (i + 1) - z i| < S) (j k : ℕ) (hj : j ≤ n) (hk : k ≤ n) : z k - z j < n * S := by
  have key : ∀ j k, j ≤ k → k ≤ n → |z k - z j| ≤ ((k : ℝ) - j) * S ∧ (j < k → |z k - z j| < ((k : ℝ) - j) * S) := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _; simp
    | succ k hjk ih =>
      intro hk
      have a := (ih (by omega)).1
      have b := h k (by omega)
      have c : |z (k + 1) - z j| < ((k + 1 : ℕ) - (j : ℝ)) * S := by
        have := abs_add_le (z (k + 1) - z k) (z k - z j)
        rw [sub_add_sub_cancel] at this; push_cast; linarith
      exact ⟨c.le, fun _ => c⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have bound : ∀ j k, j < k → k ≤ n → |z k - z j| < n * S := fun j k h1 h2 => by
    refine ((key j k h1.le h2).2 h1).trans_le (mul_le_mul_of_nonneg_right ?_ hS.le)
    have : (k : ℝ) ≤ n := by exact_mod_cast h2
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  rcases lt_trichotomy j k with h' | rfl | h'
  · exact (le_abs_self _).trans_lt (bound j k h' hk)
  · rw [sub_self]; positivity
  · have := (neg_abs_le (z j - z k)); have := bound k j h' hj; linarith

/-- one complex -/
theorem packet (W lo hi s zE yE yt : ℝ) (cE cT : Prop) (hW : 0 < W) (h1 : lo ≤ s) (h2 : s ≤ hi)
    (hE : (cE ∧ yE = 0) ∨ (¬ cE ∧ ((0 < zE ∧ yE = 1) ∨ (zE < 0 ∧ yE = -1) ∨ (zE = 0 ∧ yE = 0))))
    (ht : (cT ∧ yt = 0) ∨ (¬ cT ∧ ((0 < lo ∧ yt = 1) ∨ (hi < 0 ∧ yt = -1))))
    (rE : cE → ((hi < 0 ∧ 0 < zE ∧ -hi ≤ zE) ∨ (0 < lo ∧ zE < 0 ∧ lo ≤ -zE)) → cT)
    (rS : cT → ((0 ≤ zE ∧ lo ≤ -((W + 1) * zE)) ∨ (zE ≤ 0 ∧ -((W + 1) * zE) ≤ hi)) → cE) :
    0 ≤ (yE + yt) * (s + zE) + W * (yE * zE) := by
  rcases hE with ⟨a, rfl⟩ | ⟨a, ⟨a1, rfl⟩ | ⟨a1, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rcases ht with ⟨b, rfl⟩ | ⟨b, ⟨b1, rfl⟩ | ⟨b1, rfl⟩⟩
  · simp
  · by_contra h
    exact b (rE a (Or.inr ⟨b1, by linarith, by linarith⟩))
  · by_contra h
    exact b (rE a (Or.inl ⟨b1, by linarith, by linarith⟩))
  · by_contra h
    exact a (rS b (Or.inl ⟨a1.le, by linarith⟩))
  · nlinarith [mul_pos hW a1]
  · nlinarith [mul_pos hW a1]
  · by_contra h
    exact a (rS b (Or.inr ⟨a1.le, by linarith⟩))
  · nlinarith [mul_pos hW (neg_pos.2 a1)]
  · nlinarith [mul_pos hW (neg_pos.2 a1)]
  · simp
  · linarith
  · linarith

/-- one enzyme acting only on tiers of C -/
theorem enzyme (W x z : ℝ) {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (xc zc lo hi : ι → ℝ) (hx : ∀ i ∈ I, 0 < xc i)
    (hz : ∀ i ∈ I, lo i + z ≤ zc i ∧ zc i ≤ hi i + z) (hl : W * ∑ i ∈ I, xc i ≤ x) (h0 : x * z + ∑ i ∈ I, xc i * zc i = 0) :
    ∃ i ∈ I, (0 ≤ z ∧ lo i ≤ -((W + 1) * z)) ∨ (z ≤ 0 ∧ -((W + 1) * z) ≤ hi i) := by
  by_contra h
  push Not at h
  rcases le_total 0 z with hz0 | hz0
  · have h1 : ∑ i ∈ I, xc i * (-(W * z)) < ∑ i ∈ I, xc i * zc i :=
      Finset.sum_lt_sum_of_nonempty hI (fun i hi => mul_lt_mul_of_pos_left (by linarith [(h i hi).1 hz0, (hz i hi).1]) (hx i hi))
    rw [← Finset.sum_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_right hl hz0]
  · have h1 : ∑ i ∈ I, xc i * zc i < ∑ i ∈ I, xc i * (-(W * z)) :=
      Finset.sum_lt_sum_of_nonempty hI (fun i hi => mul_lt_mul_of_pos_left (by linarith [(h i hi).2 hz0, (hz i hi).2]) (hx i hi))
    rw [← Finset.sum_mul] at h1
    nlinarith [mul_le_mul_of_nonpos_right hl hz0]

/-- the value of an enzyme (r = 0: the top form of the tier below; 1: K; 2: P) -/
def zE (N : ℕ → ℕ) (zF : ℕ → ℕ → ℝ) (zK zP : ℝ) (t r : ℕ) : ℝ := if r = 0 then zF (t - 1) (N (t - 1)) else if r = 1 then zK else zP

/-- the law of an enzyme -/
def cE (cK cP : Prop) (cT : ℕ → Prop) (t r : ℕ) : Prop := if r = 0 then cT (t - 1) else if r = 1 then cK else cP

/-- the three rules -/
structure Closed (L : ℕ) (W : ℝ) (lo hi : ℕ → ℝ) (z : ℕ → ℕ → ℝ) (cK cP : Prop) (cT : ℕ → Prop) : Prop where
  m : ∀ t ≤ L, lo t ≤ 0 → 0 ≤ hi t → cT t
  e : ∀ t ≤ L, ∀ r < 3, (t = 0 → r ≠ 0) → cE cK cP cT t r →
    ((hi t < 0 ∧ 0 < z t r ∧ -hi t ≤ z t r) ∨ (0 < lo t ∧ z t r < 0 ∧ lo t ≤ -z t r)) → cT t
  s : ∀ t ≤ L, ∀ r < 3, (t = 0 → r ≠ 0) → cT t →
    ((0 ≤ z t r ∧ lo t ≤ -((W + 1) * z t r)) ∨ (z t r ≤ 0 ∧ -((W + 1) * z t r) ≤ hi t)) → cE cK cP cT t r

section
variable (L : ℕ) (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ) (hW : 0 < W)
  (xF : ℕ → ℕ → ℝ) (xC : ℕ → ℕ → ℕ → ℝ) (xK xP : ℝ) (zF : ℕ → ℕ → ℝ) (zC : ℕ → ℕ → ℕ → ℝ) (zK zP : ℝ) (lo hi : ℕ → ℝ)
  (hxF : ∀ t ≤ L, ∀ k ≤ N t, 0 < xF t k) (hxC : ∀ t ≤ L, ∀ i < N t, ∀ r < 3, 0 < xC t i r)
  (hlo : ∀ t ≤ L, ∀ k ≤ N t, lo t ≤ zF t k ∧ zF t k ≤ hi t)
  (hcpx : ∀ t ≤ L, ∀ i < N t, ∀ r < 3, (t = 0 → r ≠ 0) → ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
    zC t i r = (1 - θ) * zF t i + θ * zF t (i + 1) + zE N zF zK zP t r)
  (hlU : ∀ t < L, W * ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0 ≤ xF t (N t))
  (hlK : W * ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 1 ≤ xK)
  (hlP : W * ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 2 ≤ xP)
  (hT : ∀ t ≤ L, ∑ k ∈ range (N t + 1), xF t k * zF t k + ∑ i ∈ range (N t), ((if t = 0 then 0 else xC t i 0 * zC t i 0) + xC t i 1 * zC t i 1 + xC t i 2 * zC t i 2) +
    (if t = L then 0 else ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0 * zC (t + 1) i 0) = 0)
  (hK : xK * zK + ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 1 * zC t i 1 = 0)
  (hP : xP * zP + ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 2 * zC t i 2 = 0)

include hlo hcpx in
theorem sub_mem (t : ℕ) (ht : t ≤ L) (i : ℕ) (hi' : i < N t) (r : ℕ) (hr : r < 3) (h0 : t = 0 → r ≠ 0) :
    lo t + zE N zF zK zP t r ≤ zC t i r ∧ zC t i r ≤ hi t + zE N zF zK zP t r := by
  obtain ⟨θ, a, b, e⟩ := hcpx t ht i hi' r hr h0
  obtain ⟨p1, p2⟩ := hlo t ht i hi'.le
  obtain ⟨q1, q2⟩ := hlo t ht (i + 1) hi'
  have b' : 0 ≤ 1 - θ := by linarith
  rw [e]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left p1 b', mul_le_mul_of_nonneg_left q1 a, mul_le_mul_of_nonneg_left p2 b', mul_le_mul_of_nonneg_left q2 a]

/-- the sign of an enzyme outside C -/
noncomputable def yS (c : Prop) (z : ℝ) : ℝ := by classical exact if c then 0 else if 0 < z then 1 else if z < 0 then -1 else 0
theorem yS_spec (c : Prop) (z : ℝ) :
    (c ∧ yS c z = 0) ∨ (¬ c ∧ ((0 < z ∧ yS c z = 1) ∨ (z < 0 ∧ yS c z = -1) ∨ (z = 0 ∧ yS c z = 0))) := by
  classical
  unfold yS
  by_cases h : c
  · left; simp [h]
  · right; refine ⟨h, ?_⟩
    rcases lt_trichotomy z 0 with a | a | a
    · right; left; simp [h, a, a.le]
    · right; right; simp [a]
    · left; simp [h, a]
theorem yS_nonneg (c : Prop) (z : ℝ) : 0 ≤ yS c z * z := by
  rcases yS_spec c z with ⟨_, e⟩ | ⟨_, ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, e⟩⟩ <;> rw [e] <;> linarith

include hN hW hxF hxC hlo hcpx hlU hlK hlP hT hK hP in
/-- **the propagation theorem** -/
theorem propagate (cK cP : Prop) (cT : ℕ → Prop) (H : Closed L W lo hi (zE N zF zK zP) cK cP cT) :
    cK ∧ cP ∧ ∀ t ≤ L, cT t := by
  have hsub := sub_mem L N zF zC zK zP lo hi hlo hcpx
  -- every tier is in C
  have hall : ∀ t ≤ L, cT t := by
    set y : ℕ → ℝ := fun t => yS (cT t) (zF t (N t)) with hy
    set yK := yS cK zK with hyK
    set yP := yS cP zP with hyP
    have hty : ∀ t ≤ L, (cT t ∧ y t = 0) ∨ (¬ cT t ∧ ((0 < lo t ∧ y t = 1) ∨ (hi t < 0 ∧ y t = -1))) := by
      intro t ht
      rcases yS_spec (cT t) (zF t (N t)) with h | ⟨h, h'⟩
      · exact Or.inl h
      · right; refine ⟨h, ?_⟩
        obtain ⟨a, b⟩ := hlo t ht (N t) le_rfl
        have hm := fun p q => h (H.m t ht p q)
        rcases h' with ⟨p, e⟩ | ⟨p, e⟩ | ⟨p, e⟩
        · left; refine ⟨?_, e⟩; by_contra q; exact hm (by linarith) (by linarith)
        · right; refine ⟨?_, e⟩; by_contra q; exact hm (by linarith) (by linarith)
        · exact absurd (hm (by linarith) (by linarith)) id
    have hyf : ∀ t ≤ L, ∀ k ≤ N t, 0 ≤ y t * (xF t k * zF t k) := by
      intro t ht k hk
      obtain ⟨a, b⟩ := hlo t ht k hk
      have hx := hxF t ht k hk
      rcases hty t ht with ⟨_, e⟩ | ⟨_, ⟨p, e⟩ | ⟨p, e⟩⟩ <;> rw [e]
      · simp
      · have := mul_pos hx (by linarith : 0 < zF t k); linarith
      · have := mul_pos hx (by linarith : 0 < -zF t k); linarith
    let yE : ℕ → ℕ → ℝ := fun t r => if r = 0 then y (t - 1) else if r = 1 then yK else yP
    have hyE : ∀ t ≤ L, ∀ r < 3, yE t r = yS (cE cK cP cT t r) (zE N zF zK zP t r) := by
      intro t _ r _; simp only [yE, cE, zE, hy, hyK, hyP]; split_ifs <;> rfl
    let q : ℕ → ℕ → ℕ → ℝ := fun t i r => xC t i r * ((yE t r + y t) * zC t i r + W * (yE t r * zE N zF zK zP t r))
    have hq : ∀ t ≤ L, ∀ i < N t, ∀ r < 3, (t = 0 → r ≠ 0) → 0 ≤ q t i r := by
      intro t ht i hi' r hr h0
      obtain ⟨a, b⟩ := hsub t ht i hi' r hr h0
      have := packet W (lo t) (hi t) (zC t i r - zE N zF zK zP t r) (zE N zF zK zP t r) (yE t r) (y t) _ (cT t) hW (by linarith) (by linarith)
        (by rw [hyE t ht r hr]; exact yS_spec _ _) (hty t ht) (H.e t ht r hr h0) (H.s t ht r hr h0)
      rw [sub_add_cancel] at this
      exact mul_nonneg (hxC t ht i hi' r hr).le this
    have hR : ∀ t ≤ L, 0 ≤ ∑ i ∈ range (N t), ((if t = 0 then 0 else q t i 0) + q t i 1 + q t i 2) := by
      intro t ht
      refine Finset.sum_nonneg (fun i hi' => ?_)
      have hi'' := mem_range.1 hi'
      have h1 := hq t ht i hi'' 1 (by norm_num) (by norm_num)
      have h2 := hq t ht i hi'' 2 (by norm_num) (by norm_num)
      split_ifs with h
      · linarith
      · have := hq t ht i hi'' 0 (by norm_num) (fun h' => absurd h' h); linarith
    -- the forms of a tier pay for the enzyme of the next tier
    have hform : ∀ t ≤ L, y t * (xF t 0 * zF t 0) + (if t = L then 0 else y t * zF t (N t) * (W * ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0)) ≤
        ∑ k ∈ range (N t + 1), y t * (xF t k * zF t k) := by
      intro t ht
      rw [Finset.sum_range_succ]
      have h1 : y t * (xF t 0 * zF t 0) ≤ ∑ k ∈ range (N t), y t * (xF t k * zF t k) :=
        Finset.single_le_sum (f := fun k => y t * (xF t k * zF t k)) (fun k hk => hyf t ht k (mem_range.1 hk).le) (mem_range.2 (hN t))
      have h2 := hyf t ht (N t) le_rfl
      split_ifs with h
      · linarith
      · have h3 := mul_le_mul_of_nonneg_left (hlU t (by omega)) (yS_nonneg (cT t) (zF t (N t)))
        change y t * zF t (N t) * _ ≤ y t * zF t (N t) * _ at h3
        linarith
    have hKe := mul_le_mul_of_nonneg_left hlK (yS_nonneg cK zK)
    have hPe := mul_le_mul_of_nonneg_left hlP (yS_nonneg cP zP)
    rw [← hyK] at hKe; rw [← hyP] at hPe
    -- shift of the enzyme terms
    have shift : ∀ F : ℕ → ℝ, ∑ t ∈ range (L + 1), (if t = L then 0 else F t) = ∑ t ∈ range (L + 1), (if t = 0 then 0 else F (t - 1)) := by
      intro F
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [ite_true, add_zero, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl (fun t ht => by rw [ite_eq_right (mem_range.1 ht).ne])
    have hsum : ∑ t ∈ range (L + 1), y t * (xF t 0 * zF t 0) + ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), ((if t = 0 then 0 else q t i 0) + q t i 1 + q t i 2) ≤ 0 := by
      have e0 : ∑ t ∈ range (L + 1), y t * (∑ k ∈ range (N t + 1), xF t k * zF t k + ∑ i ∈ range (N t), ((if t = 0 then 0 else xC t i 0 * zC t i 0) + xC t i 1 * zC t i 1 + xC t i 2 * zC t i 2) +
          (if t = L then 0 else ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0 * zC (t + 1) i 0)) = 0 :=
        Finset.sum_eq_zero (fun t ht => by rw [hT t (by have := mem_range.1 ht; omega), mul_zero])
      have e1 : ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), ((if t = 0 then 0 else q t i 0) + q t i 1 + q t i 2) =
          ∑ t ∈ range (L + 1), y t * ∑ i ∈ range (N t), ((if t = 0 then 0 else xC t i 0 * zC t i 0) + xC t i 1 * zC t i 1 + xC t i 2 * zC t i 2) +
          ∑ t ∈ range (L + 1), (if t = 0 then 0 else (fun t => y t * ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0 * zC (t + 1) i 0 +
            y t * zF t (N t) * (W * ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0)) (t - 1)) +
          (yK * ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 1 * zC t i 1 + yK * zK * (W * ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 1)) +
          (yP * ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 2 * zC t i 2 + yP * zP * (W * ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 2)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rcases Nat.eq_zero_or_pos t with h | h
        · subst h; simp only [ite_true, add_zero, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [q, yE, zE]; norm_num; ring
        · have h' : t - 1 + 1 = t := by omega
          simp only [h.ne', ite_false, h', ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [q, yE, zE]; norm_num; ring
      rw [← shift (fun t => y t * ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0 * zC (t + 1) i 0 +
            y t * zF t (N t) * (W * ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0))] at e1
      have e2 : ∑ t ∈ range (L + 1), (y t * (xF t 0 * zF t 0) + (if t = L then 0 else y t * zF t (N t) * (W * ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0))) ≤
          ∑ t ∈ range (L + 1), ∑ k ∈ range (N t + 1), y t * (xF t k * zF t k) :=
        Finset.sum_le_sum (fun t ht => hform t (by have := mem_range.1 ht; omega))
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero] at e0 e2
      have e3 : ∀ A B : ℕ → ℝ, ∑ t ∈ range (L + 1), (if t = L then 0 else A t + B t) =
          ∑ t ∈ range (L + 1), (if t = L then 0 else A t) + ∑ t ∈ range (L + 1), (if t = L then 0 else B t) := by
        intro A B; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun t _ => by split_ifs <;> simp)
      rw [e3] at e1
      simp only [← Finset.mul_sum] at e2
      have k1 : yK * (xK * zK + ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 1 * zC t i 1) = 0 := by rw [hK, mul_zero]
      have p1 : yP * (xP * zP + ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 2 * zC t i 2) = 0 := by rw [hP, mul_zero]
      rw [e1]
      simp only [Finset.sum_add_distrib, mul_add] at e0 k1 p1 ⊢
      linarith
    intro t ht
    have h0 : 0 ≤ ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), ((if t = 0 then 0 else q t i 0) + q t i 1 + q t i 2) :=
      Finset.sum_nonneg (fun t ht => hR t (by have := mem_range.1 ht; omega))
    have h1 : y t * (xF t 0 * zF t 0) ≤ ∑ t ∈ range (L + 1), y t * (xF t 0 * zF t 0) :=
      Finset.single_le_sum (f := fun t => y t * (xF t 0 * zF t 0)) (fun u hu => hyf u (by have := mem_range.1 hu; omega) 0 (Nat.zero_le _)) (mem_range.2 (by omega))
    have hx := hxF t ht 0 (Nat.zero_le _)
    obtain ⟨a, b⟩ := hlo t ht 0 (Nat.zero_le _)
    rcases hty t ht with ⟨h, _⟩ | ⟨_, ⟨p, e⟩ | ⟨p, e⟩⟩
    · exact h
    · rw [e] at h1; have := mul_pos hx (by linarith : 0 < zF t 0); linarith
    · rw [e] at h1; have := mul_pos hx (by linarith : 0 < -zF t 0); linarith
  -- K and P
  have hE : ∀ r, 1 ≤ r → r < 3 → ∀ x z : ℝ, (∀ t, zE N zF zK zP t r = z) → W * ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i r ≤ x →
      x * z + ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i r * zC t i r = 0 → ∃ t ≤ L, cE cK cP cT t r := by
    intro r hr1 hr x z hz hl h0
    rw [Finset.sum_sigma'] at hl h0
    obtain ⟨⟨t, i⟩, hm, h⟩ := enzyme W x z ((range (L + 1)).sigma (fun t => range (N t))) ⟨⟨0, 0⟩, by simp; exact hN 0⟩
      (fun s => xC s.1 s.2 r) (fun s => zC s.1 s.2 r) (fun s => lo s.1) (fun s => hi s.1)
      (fun s hs => by simp only [mem_sigma, mem_range] at hs; exact hxC _ (by omega) _ hs.2 r hr)
      (fun s hs => by simp only [mem_sigma, mem_range] at hs; have := hsub s.1 (by omega) s.2 hs.2 r hr (fun _ => by omega); rwa [hz] at this)
      hl h0
    simp only [mem_sigma, mem_range] at hm
    exact ⟨t, by omega, H.s t (by omega) r hr (fun _ => by omega) (hall t (by omega)) (by rw [hz]; exact h)⟩
  refine ⟨?_, ?_, hall⟩
  · obtain ⟨t, _, h⟩ := hE 1 le_rfl (by norm_num) xK zK (fun _ => rfl) hlK hK; simpa [cE] using h
  · obtain ⟨t, _, h⟩ := hE 2 (by norm_num) (by norm_num) xP zP (fun _ => rfl) hlP hP; simpa [cE] using h
end
end EL.Propag
