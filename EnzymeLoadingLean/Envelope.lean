/-
  Phase 47: **the envelope of the tiers** (first half of the short proof of the safe side of Theorem 25).

  lo t, hi t: the smallest and the largest z of the forms of tier t; a t: z of its top form.  The values of the enzymes that are
  forced by their substrates lie in [-p, 1] with 0 ≤ p ≤ 1.  Every tier is of one of the following classes (`Cls`):
  mixed (both signs); negative or positive and starting from a small value; or alternating with the top form above.
  With the width of a tier < n_t × (spread of the enzyme values) this bounds every tier by the sequence of Theorem 25,
      Δ_t = (Π_t + d_t) + c_t p ,      Δ_{t+1} = (n_t + 1) Δ_t + (-1)^t (1 - p) .
-/
import EnzymeLoadingLean.Path

set_option Elab.async false

namespace EL.Env
open Finset EL.Path

/-- the bound of the spread at tier t -/
noncomputable def Dl (n : ℕ → ℝ) (p : ℝ) (t : ℕ) : ℝ := (Pi n t + d n t) + c n t * p

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

theorem Dl_zero : Dl n p 0 = 1 + p := by simp [Dl, Pi, d, c, prI_self]
theorem Dl_succ (t : ℕ) : Dl n p (t + 1) = (n t + 1) * Dl n p t + (-1) ^ t * (1 - p) := by
  have e1 : Pi n (t + 1) = Pi n t * (n t + 1) := prI_succ n 0 t (Nat.zero_le _)
  have e2 : d n (t + 1) = (n t + 1) * d n t + (-1) ^ t := rfl
  unfold Dl; rw [c_succ, e1, e2]; ring
theorem Dl_even (t : ℕ) (h : t % 2 = 0) : Dl n p (t + 1) = (n t + 1) * Dl n p t + (1 - p) := by
  rw [Dl_succ, Even.neg_one_pow (Nat.even_iff.2 h), one_mul]
theorem Dl_odd (t : ℕ) (h : t % 2 = 1) : Dl n p (t + 1) = (n t + 1) * Dl n p t - (1 - p) := by
  rw [Dl_succ, Odd.neg_one_pow (Nat.odd_iff.2 h)]; ring

include hn hp0 hp1 in
theorem Dl_low (t : ℕ) : 1 + p ≤ Dl n p t ∧ (1 ≤ t → 3 + p ≤ Dl n p t) ∧ Dl n p t ≤ Dl n p (t + 1) := by
  have key : ∀ t, 1 + p ≤ Dl n p t → Dl n p t ≤ Dl n p (t + 1) := fun t h => by
    have h1 := hn t
    have h2 : Dl n p t ≤ n t * Dl n p t := by nlinarith
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · rw [Dl_even n p t e]; linarith
    · rw [Dl_odd n p t e]; linarith
  have h1 : ∀ t, 1 ≤ t → 3 + p ≤ Dl n p t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rw [Dl_even n p 0 rfl, Dl_zero]; have := hn 0; nlinarith
    | succ t _ ih => exact ih.trans (key t (by linarith))
  have h0 : 1 + p ≤ Dl n p t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, Dl_zero]
    · have := h1 t h; linarith
  exact ⟨h0, h1 t, key t h0⟩
include hn hp0 hp1 in
theorem Dl_mono (s t : ℕ) (h : s ≤ t) : Dl n p s ≤ Dl n p t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ih.trans (Dl_low n hn p hp0 hp1 t).2.2

variable (L : ℕ) (lo hi a : ℕ → ℝ)

/-- the classes of a tier -/
def Cls (t : ℕ) : Prop :=
  (lo t ≤ 0 ∧ 0 ≤ hi t) ∨
  (hi t < 0 ∧ (-hi t ≤ 1 ∨ (1 ≤ t ∧ 0 < a (t - 1) ∧ -hi t ≤ a (t - 1)))) ∨
  (0 < lo t ∧ (lo t ≤ p ∨ (1 ≤ t ∧ a (t - 1) < 0 ∧ lo t ≤ -a (t - 1)) ∨ (t < L ∧ a t ≤ 1)))

/-- the data of the envelope -/
structure Data : Prop where
  cls : ∀ t ≤ L, Cls p L lo hi a t
  mem : ∀ t ≤ L, lo t ≤ a t ∧ a t ≤ hi t
  width : ∀ t ≤ L, ∀ α β : ℝ, p ≤ α → 1 ≤ β → (1 ≤ t → -α ≤ a (t - 1) ∧ a (t - 1) ≤ β) → hi t - lo t < n t * (α + β)

variable (H : Data n p L lo hi a)

include hn hp0 hp1 H in
/-- the negative extreme of a tier -/
theorem neg_ext (t : ℕ) (ht : t ≤ L) (D : ℝ) (h0 : 1 + p ≤ D) (h1 : 1 ≤ t → a (t - 1) + p ≤ D ∧ -a (t - 1) + 1 ≤ D) :
    hi t - lo t < n t * D ∧ (-lo t < 1 + n t * D ∨ (1 ≤ t ∧ hi t < 0 ∧ 1 < a (t - 1) ∧ -lo t < (1 + n t) * a (t - 1) + n t * p)) := by
  have hnt := hn t
  have hw : hi t - lo t < n t * D := by
    by_cases ht0 : 1 ≤ t
    · obtain ⟨e1, e2⟩ := h1 ht0
      rcases le_total 0 (a (t - 1)) with h | h
      · refine (H.width t ht p (max (a (t - 1)) 1) le_rfl (le_max_right _ _) (fun _ => ⟨by linarith, le_max_left _ _⟩)).trans_le ?_
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rcases max_cases (a (t - 1)) 1 with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
      · refine (H.width t ht (max (-a (t - 1)) p) 1 (le_max_right _ _) le_rfl (fun _ => ⟨by have := le_max_left (-a (t - 1)) p; linarith, by linarith⟩)).trans_le ?_
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rcases max_cases (-a (t - 1)) p with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
    · refine (H.width t ht p 1 le_rfl le_rfl (fun h => absurd h ht0)).trans_le (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  refine ⟨hw, ?_⟩
  have hnD : 0 < n t * D := mul_pos (by linarith) (by linarith)
  rcases H.cls t ht with ⟨_, h⟩ | ⟨h, h' | ⟨t0, a0, h'⟩⟩ | ⟨h, _⟩
  · left; linarith
  · left; linarith
  · by_cases ha1 : a (t - 1) ≤ 1
    · left; linarith
    · right
      push Not at ha1
      have := H.width t ht p (a (t - 1)) le_rfl ha1.le (fun _ => ⟨by linarith, le_rfl⟩)
      exact ⟨t0, h, ha1, by linarith⟩
  · left; linarith

include hn hp0 hp1 H in
/-- the positive extreme of a tier -/
theorem pos_ext (t : ℕ) (ht : t ≤ L) (D : ℝ) (h0 : 1 + p ≤ D) (h1 : 1 ≤ t → a (t - 1) + p ≤ D ∧ -a (t - 1) + 1 ≤ D) :
    hi t < 1 + n t * D ∨ (1 ≤ t ∧ 0 < lo t ∧ 1 < -a (t - 1) ∧ hi t < (1 + n t) * -a (t - 1) + n t) := by
  have hnt := hn t
  have hw := (neg_ext n hn p hp0 hp1 L lo hi a H t ht D h0 h1).1
  have hnD : 0 < n t * D := mul_pos (by linarith) (by linarith)
  rcases H.cls t ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, h' | ⟨t0, a0, h'⟩ | ⟨_, h'⟩⟩
  · left; linarith
  · left; linarith
  · left; linarith
  · by_cases ha1 : -a (t - 1) ≤ 1
    · left; linarith
    · right
      push Not at ha1
      have := H.width t ht (-a (t - 1)) 1 (by linarith) le_rfl (fun _ => ⟨by linarith, by linarith⟩)
      exact ⟨t0, h, ha1, by linarith⟩
  · left; have := (H.mem t ht).1; linarith

/-- the bounds of tier t; e = 0 in general, e = 1 above a mixed tier -/
def Bd (e : ℝ) (t : ℕ) : Prop :=
  -lo t + 1 < Dl n p (t + 1) - e ∧ hi t + p < Dl n p (t + 1) - e - (if t % 2 = 0 then 1 - p else 0)

include hn hp0 hp1 H in
/-- one step of the envelope -/
theorem Bd_step (e : ℝ) (he : e = 0 ∨ e = 1) (t : ℕ) (ht : t + 1 ≤ L) (h : Bd n p lo hi e t) : Bd n p lo hi e (t + 1) := by
  obtain ⟨h1, h2⟩ := h
  have hnt := hn (t + 1)
  obtain ⟨m1, m2⟩ := H.mem t (by omega)
  obtain ⟨-, D3, -⟩ := Dl_low n hn p hp0 hp1 (t + 1)
  have D3 := D3 (by omega)
  have he1 : e ≤ 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have he0 : 0 ≤ e := by rcases he with h | h <;> rw [h] <;> norm_num
  have hif : 0 ≤ (if t % 2 = 0 then 1 - p else 0) := by split_ifs <;> linarith
  have hD : 1 + p ≤ Dl n p (t + 1) - e := by linarith
  have hD' : 1 ≤ t + 1 → a (t + 1 - 1) + p ≤ Dl n p (t + 1) - e ∧ -a (t + 1 - 1) + 1 ≤ Dl n p (t + 1) - e := fun _ => by
    rw [Nat.add_sub_cancel]; exact ⟨by linarith, by linarith⟩
  have x1 := (neg_ext n hn p hp0 hp1 L lo hi a H (t + 1) ht _ hD hD').2
  have x2 := pos_ext n hn p hp0 hp1 L lo hi a H (t + 1) ht _ hD hD'
  rw [Nat.add_sub_cancel] at x1 x2
  set N := n (t + 1)
  set D := Dl n p (t + 1)
  have hNe : 0 ≤ (N - 1) * e := mul_nonneg (by linarith) he0
  have hNp : 0 ≤ (N - 1) * (1 - p) := mul_nonneg (by linarith) (by linarith)
  rcases Nat.mod_two_eq_zero_or_one t with par | par
  · -- t + 1 odd
    have par' : (t + 1) % 2 = 1 := by omega
    unfold Bd; rw [Dl_odd n p (t + 1) par', ite_eq_right (by omega)]
    rw [ite_eq_left par] at h2
    constructor
    · rcases x1 with x | ⟨_, _, _, x⟩
      · nlinarith
      · have hq := mul_lt_mul_of_pos_left (show a t < D - e - 1 by linarith) (by linarith : 0 < 1 + N)
        rcases he with rfl | rfl <;> nlinarith
    · rcases x2 with x | ⟨_, _, _, x⟩
      · nlinarith
      · have hq := mul_lt_mul_of_pos_left (show -a t < D - e - 1 by linarith) (by linarith : 0 < 1 + N)
        rcases he with rfl | rfl <;> nlinarith
  · -- t + 1 even
    have par' : (t + 1) % 2 = 0 := by omega
    unfold Bd; rw [Dl_even n p (t + 1) par', ite_eq_left par']
    rw [ite_eq_right (by omega)] at h2
    constructor
    · rcases x1 with x | ⟨_, _, _, x⟩
      · nlinarith
      · have hq := mul_lt_mul_of_pos_left (show a t < D - e - p by linarith) (by linarith : 0 < 1 + N)
        rcases he with rfl | rfl <;> nlinarith
    · rcases x2 with x | ⟨_, _, _, x⟩
      · nlinarith
      · have hq := mul_lt_mul_of_pos_left (show -a t < D - e - 1 by linarith) (by linarith : 0 < 1 + N)
        rcases he with rfl | rfl <;> nlinarith

include hn hp0 hp1 H in
/-- **the envelope** -/
theorem env (t : ℕ) (ht : t ≤ L) : Bd n p lo hi 0 t := by
  induction t with
  | zero =>
    have hD : 1 + p ≤ Dl n p 0 := (Dl_zero n p).ge
    have h0 := hn 0
    have x1 := (neg_ext n hn p hp0 hp1 L lo hi a H 0 ht _ hD (fun h => absurd h (by norm_num))).2
    have x2 := pos_ext n hn p hp0 hp1 L lo hi a H 0 ht _ hD (fun h => absurd h (by norm_num))
    unfold Bd; rw [Dl_even n p 0 rfl, ite_eq_left rfl]
    rw [Dl_zero] at *
    constructor
    · rcases x1 with x | ⟨h, _⟩
      · linarith
      · exact absurd h (by norm_num)
    · rcases x2 with x | ⟨h, _⟩
      · linarith
      · exact absurd h (by norm_num)
  | succ t ih => exact Bd_step n hn p hp0 hp1 L lo hi a H 0 (Or.inl rfl) t ht (ih (by omega))

include hn hp0 hp1 H in
/-- the spread at tier t -/
theorem spread (t : ℕ) (ht : t ≤ L) : 1 + p ≤ Dl n p t ∧ (1 ≤ t → a (t - 1) + p ≤ Dl n p t ∧ -a (t - 1) + 1 ≤ Dl n p t) := by
  refine ⟨(Dl_low n hn p hp0 hp1 t).1, fun h => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  obtain ⟨h1, h2⟩ := env n hn p hp0 hp1 L lo hi a H s (by omega)
  obtain ⟨m1, m2⟩ := H.mem s (by omega)
  have hif : 0 ≤ (if s % 2 = 0 then 1 - p else 0) := by split_ifs <;> linarith
  rw [Nat.add_sub_cancel]; exact ⟨by linarith, by linarith⟩

include hn hp0 hp1 H in
/-- **above a mixed tier the envelope is lower by 1** -/
theorem env_mixed (i : ℕ) (hi1 : lo i ≤ 0) (hi2 : 0 ≤ hi i) (t : ℕ) (hit : i ≤ t) : t ≤ L → Bd n p lo hi 1 t := by
  induction t, hit using Nat.le_induction with
  | base =>
    intro ht
    obtain ⟨s1, s2⟩ := spread n hn p hp0 hp1 L lo hi a H i ht
    have hw := (neg_ext n hn p hp0 hp1 L lo hi a H i ht _ s1 s2).1
    have hni := hn i
    unfold Bd
    rcases Nat.mod_two_eq_zero_or_one i with par | par
    · rw [Dl_even n p i par, ite_eq_left par]; constructor <;> nlinarith
    · have D3 := (Dl_low n hn p hp0 hp1 i).2.1 (by omega)
      rw [Dl_odd n p i par, ite_eq_right (by omega)]; constructor <;> nlinarith
  | succ t _ ih => intro ht; exact Bd_step n hn p hp0 hp1 L lo hi a H 1 (Or.inr rfl) t ht (ih (by omega))
end
end EL.Env
