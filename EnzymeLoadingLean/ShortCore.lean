/-
  Phase 47: **the four forms exclude every pattern of signs** (`core`), the last part of the short proof of the safe side.

  ω = W + 1; the tiers are 0 .. l + 1 (so the last tier is l + 1, l ≥ 1).  `Forms` lists what is used of the four quadratic
  forms of Theorem 25.  `chain` follows the large values of the tiers downwards to the tier r where they start; the value
  at tier l is then less than X_r + Y_r p, which is exactly the pair (X_r, Y_r) of the form Q_r.
-/
import EnzymeLoadingLean.Envelope

set_option Elab.async false

namespace EL.Env
open Finset EL.Path

/-- if z > Y and z p ≤ X + Y p, z < A + B p then the form is negative -/
theorem noSol (z X Y A B p : ℝ) (hB : 0 ≤ B) (hY : Y < z) (hq : 0 ≤ z ^ 2 - (Y + A) * z + (Y * A - B * X)) (h1 : z * p ≤ X + Y * p) (h2 : z < A + B * p) : False := by
  have a := mul_lt_mul_of_pos_left h2 (sub_pos.2 hY)
  have b := mul_le_mul_of_nonneg_left h1 hB
  nlinarith

section
variable (n : ℕ → ℝ) (l : ℕ)

/-- the coefficients of the form Q_r: S1, S2 are the sums over the tiers above r of the parity of l and of the other one -/
noncomputable def S1 (r : ℕ) : ℝ := WSI n (fun j => if j % 2 = l % 2 then n j else 0) (r + 1) (l + 1)
noncomputable def S2 (r : ℕ) : ℝ := WSI n (fun j => if j % 2 = l % 2 then 0 else n j) (r + 1) (l + 1)
noncomputable def Rr (r : ℕ) : ℝ := prI n (r + 1) (l + 1)
noncomputable def Xr (r : ℕ) : ℝ := n r * (Pi n r + d n r) * Rr n l r + S1 n l r
noncomputable def Yr (r : ℕ) : ℝ := n r * c n r * Rr n l r + S2 n l r

/-- what is used of the forms: ω is above the root of each -/
structure Forms (ω : ℝ) : Prop where
  mid : ∀ r ≤ l, Yr n l r + (n (l + 1) + 1) * Xr n l r ≤ ω ∧
    0 ≤ ω ^ 2 - (Yr n l r + (n (l + 1) + 1) * Xr n l r) * ω - n (l + 1) * Xr n l r
  last : (l + 1) % 2 = 0 → (c n (l + 1) - 1) + n (l + 1) * (Pi n (l + 1) + d n (l + 1)) ≤ ω ∧
    0 ≤ ω ^ 2 - ((c n (l + 1) - 1) + n (l + 1) * (Pi n (l + 1) + d n (l + 1))) * ω - n (l + 1) * (Pi n (l + 1) + d n (l + 1))
  main : (l + 1) % 2 = 1 → (c n l - 1) + n (l + 1) * ((n l + 1) * (Pi n l + d n l) + 1) ≤ ω ∧
    0 ≤ ω ^ 2 - ((c n l - 1) + n (l + 1) * ((n l + 1) * (Pi n l + d n l) + 1)) * ω - n (l + 1) * (n l * (Pi n l + d n l) - (c n l - 1))
  extra : (l + 1) % 2 = 1 → 0 ≤ ω ^ 2 - (Yr n l 1 + n (l + 1) * (Xr n l 1 + Rr n l 1)) * ω - n (l + 1) * (Xr n l 1 + Rr n l 1)

variable (hn : ∀ u, 1 ≤ n u)

include hn in
theorem S_facts (r : ℕ) (hr : r ≤ l) : 0 ≤ S1 n l r ∧ 0 ≤ S2 n l r ∧ S1 n l r + S2 n l r = Rr n l r - 1 ∧ 1 ≤ Rr n l r ∧ (r < l → 1 ≤ S1 n l r) := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  refine ⟨WSI_nonneg n h0 _ (fun j => by split_ifs <;> simp [h0]) _ _, WSI_nonneg n h0 _ (fun j => by split_ifs <;> simp [h0]) _ _, ?_, prI_ge_one n h0 _ _, fun h => ?_⟩
  · unfold S1 S2 Rr
    rw [← WSI_add, prI_telescope n _ _ (by omega)]
    have : (fun j => (if j % 2 = l % 2 then n j else 0) + (if j % 2 = l % 2 then 0 else n j)) = n := by ext j; split_ifs <;> ring
    rw [this]; ring
  · unfold S1; rw [WSI_succ n _ _ _ (by omega), ite_eq_left rfl]
    have := WSI_nonneg n h0 (fun j => if j % 2 = l % 2 then n j else 0) (fun j => by split_ifs <;> simp [h0]) (r + 1) l
    have := mul_nonneg (by linarith [h0 l] : 0 ≤ n l + 1) this
    linarith [hn l]

theorem cd (k : ℕ) : c n k + d n k = Pi n k := by unfold c; ring

include hn in
theorem Pi_ge (k : ℕ) (h : 1 ≤ k) : 2 ≤ Pi n k := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold Pi; rw [prI_succ n 0 m (Nat.zero_le _)]
  nlinarith [prI_ge_one n h0 0 m, hn m]

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- the value of a chain which starts at tier r; e is the parity of the tiers where it is positive -/
noncomputable def Gr (r e t : ℕ) : ℝ := n r * Dl n p r * prI n (r + 1) (t + 1) + WSI n (fun j => n j * if (j + e) % 2 = 0 then 1 else p) (r + 1) (t + 1)

theorem Gr_self (r e : ℕ) : Gr n p r e r = n r * Dl n p r := by simp [Gr, prI_self, WSI_empty]
theorem Gr_succ (r e t : ℕ) (h : r ≤ t) : Gr n p r e (t + 1) = (1 + n (t + 1)) * Gr n p r e t + n (t + 1) * if (t + 1 + e) % 2 = 0 then 1 else p := by
  unfold Gr; rw [prI_succ n _ _ (by omega), WSI_succ n _ _ _ (by omega)]; ring
theorem Gr_top (r : ℕ) : Gr n p r l l = Xr n l r + Yr n l r * p := by
  have e : WSI n (fun j => n j * if (j + l) % 2 = 0 then 1 else p) (r + 1) (l + 1) = S1 n l r + p * S2 n l r := by
    unfold S1 S2; rw [← WSI_smul, ← WSI_add]; congr 1; ext j
    by_cases h : j % 2 = l % 2
    · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_left h]; ring
    · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right h]; ring
  unfold Gr; rw [e]; unfold Xr Yr Dl Rr; ring

variable (lo hi a : ℕ → ℝ) (H : Data n p (l + 1) lo hi a)

/-- the extreme of tier t in the direction of the chain -/
def ext (lo hi : ℕ → ℝ) (e t : ℕ) : ℝ := if (t + e) % 2 = 0 then hi t else -lo t

include hn hp0 hp1 H in
/-- **the chain above a mixed tier** -/
theorem chain (i : ℕ) (hi1 : lo i ≤ 0) (hi2 : 0 ≤ hi i) (e t : ℕ) (hit : i ≤ t) : t ≤ l → 0 ≤ ext lo hi e t →
    ∃ r ≤ t, ext lo hi e t < Gr n p r e t ∧ ∀ u ≤ t, hi u < Gr n p r e t := by
  have E := env n hn p hp0 hp1 _ lo hi a H
  have below : ∀ u t, u < t → t ≤ l → hi u < n t * Dl n p t := by
    intro u t h1 h2
    have h3 := (E u (by omega)).2
    have h4 := Dl_mono n hn p hp0 hp1 (u + 1) t h1
    have h5 := (Dl_low n hn p hp0 hp1 t).1
    have : 0 ≤ (if u % 2 = 0 then 1 - p else 0) := by split_ifs <;> linarith
    nlinarith [hn t]
  induction t, hit using Nat.le_induction with
  | base =>
    intro ht _
    obtain ⟨s1, s2⟩ := spread n hn p hp0 hp1 _ lo hi a H i (by omega)
    have hw := (neg_ext n hn p hp0 hp1 _ lo hi a H i (by omega) _ s1 s2).1
    refine ⟨i, le_rfl, ?_, fun u hu => ?_⟩ <;> rw [Gr_self]
    · unfold ext; split_ifs <;> linarith
    · rcases Nat.lt_or_eq_of_le hu with h | rfl
      · exact below u i h ht
      · linarith
  | succ t hit ih =>
    intro ht h0
    have ih := ih (by omega)
    obtain ⟨b1, b2⟩ := env_mixed n hn p hp0 hp1 _ lo hi a H i hi1 hi2 t hit (by omega)
    have hif : 0 ≤ (if t % 2 = 0 then 1 - p else 0) := by split_ifs <;> linarith
    obtain ⟨m1, m2⟩ := H.mem t (by omega)
    have D3 := (Dl_low n hn p hp0 hp1 (t + 1)).2.1 (by omega)
    have hN := hn (t + 1)
    have hD : 1 + p ≤ Dl n p (t + 1) - 1 := by linarith
    have hD' : 1 ≤ t + 1 → a (t + 1 - 1) + p ≤ Dl n p (t + 1) - 1 ∧ -a (t + 1 - 1) + 1 ≤ Dl n p (t + 1) - 1 := fun _ => by
      rw [Nat.add_sub_cancel]; exact ⟨by linarith, by linarith⟩
    obtain ⟨hw, x1⟩ := neg_ext n hn p hp0 hp1 _ lo hi a H (t + 1) (by omega) _ hD hD'
    have x2 := pos_ext n hn p hp0 hp1 _ lo hi a H (t + 1) (by omega) _ hD hD'
    rw [Nat.add_sub_cancel] at x1 x2
    -- a new start at t + 1
    have start : ext lo hi e (t + 1) < n (t + 1) * Dl n p (t + 1) → hi (t + 1) < n (t + 1) * Dl n p (t + 1) →
        ∃ r ≤ t + 1, ext lo hi e (t + 1) < Gr n p r e (t + 1) ∧ ∀ u ≤ t + 1, hi u < Gr n p r e (t + 1) := fun h1 h2 => by
      refine ⟨t + 1, le_rfl, ?_, fun u hu => ?_⟩ <;> rw [Gr_self]
      · exact h1
      · rcases Nat.lt_or_eq_of_le hu with h | rfl
        · exact below u _ h ht
        · exact h2
    have go : ∀ v w : ℝ, 1 < v → 0 ≤ w → v ≤ ext lo hi e t → ext lo hi e (t + 1) < (1 + n (t + 1)) * v + n (t + 1) * w →
        (if (t + 1 + e) % 2 = 0 then 1 else p) = w → (hi (t + 1) ≤ ext lo hi e (t + 1) ∨ hi (t + 1) < 0) →
        ∃ r ≤ t + 1, ext lo hi e (t + 1) < Gr n p r e (t + 1) ∧ ∀ u ≤ t + 1, hi u < Gr n p r e (t + 1) := fun v w h1 hw0 h2 h3 h4 h5 => by
      obtain ⟨r, hr, g1, g2⟩ := ih (by linarith)
      have g3 : (1 + n (t + 1)) * v < (1 + n (t + 1)) * Gr n p r e t := mul_lt_mul_of_pos_left (by linarith) (by linarith)
      have g4 : 0 ≤ n (t + 1) * w := mul_nonneg (by linarith) hw0
      have g5 : 0 < n (t + 1) * Gr n p r e t := mul_pos (by linarith) (by linarith)
      refine ⟨r, by omega, ?_, fun u hu => ?_⟩ <;> rw [Gr_succ n p r e t hr, h4]
      · linarith
      · rcases Nat.lt_or_eq_of_le hu with h | rfl
        · have := g2 u (by omega); linarith
        · rcases h5 with h | h <;> linarith
    rcases Nat.mod_two_eq_zero_or_one (t + 1 + e) with par | par
    · have e1 : ext lo hi e (t + 1) = hi (t + 1) := by unfold ext; rw [ite_eq_left par]
      have e2 : ext lo hi e t = -lo t := by unfold ext; rw [ite_eq_right (by omega)]
      rcases x2 with x | ⟨_, _, y, x⟩
      · exact start (by rw [e1]; nlinarith) (by nlinarith)
      · exact go (-a t) 1 y zero_le_one (by rw [e2]; linarith) (by rw [e1]; linarith) (by rw [ite_eq_left par]) (Or.inl e1.ge)
    · have e1 : ext lo hi e (t + 1) = -lo (t + 1) := by unfold ext; rw [ite_eq_right (by omega)]
      have e2 : ext lo hi e t = hi t := by unfold ext; rw [ite_eq_left (by omega)]
      rw [e1] at h0
      rcases x1 with x | ⟨_, z, y, x⟩
      · exact start (by rw [e1]; nlinarith) (by nlinarith)
      · exact go (a t) p y hp0 (by rw [e2]; linarith) (by rw [e1]; linarith) (by rw [ite_eq_right (by omega)]) (Or.inr z)

include hn hp0 hp1 H in
/-- **the chain without a mixed tier**: the start may add its own small value -/
theorem chain' (e t : ℕ) : t ≤ l → 0 < ext lo hi e t → ((t + e) % 2 = 0 ∧ a t ≤ 1) ∨
    ∃ r ≤ t, ext lo hi e t < Gr n p r e t + (if (r + e) % 2 = 0 then p else 1) * prI n (r + 1) (t + 1) := by
  have h00 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have st : ∀ t ≤ l, ext lo hi e t < n t * Dl n p t + (if (t + e) % 2 = 0 then p else 1) →
      ∃ r ≤ t, ext lo hi e t < Gr n p r e t + (if (r + e) % 2 = 0 then p else 1) * prI n (r + 1) (t + 1) := fun t _ h =>
    ⟨t, le_rfl, by rw [Gr_self, prI_self, mul_one]; exact h⟩
  -- a tier which starts by itself
  have base : ∀ t ≤ l, 0 < ext lo hi e t → ((t + e) % 2 = 0 ∧ a t ≤ 1) ∨ (∃ r ≤ t, ext lo hi e t < Gr n p r e t + (if (r + e) % 2 = 0 then p else 1) * prI n (r + 1) (t + 1)) ∨
      (1 ≤ t ∧ (((t + e) % 2 = 0 ∧ p < -a (t - 1) ∧ lo t ≤ -a (t - 1)) ∨ ((t + e) % 2 = 1 ∧ 1 < a (t - 1) ∧ -hi t ≤ a (t - 1)))) := by
    intro t ht h0
    obtain ⟨s1, s2⟩ := spread n hn p hp0 hp1 _ lo hi a H t (by omega)
    have hw := (neg_ext n hn p hp0 hp1 _ lo hi a H t (by omega) _ s1 s2).1
    rcases Nat.mod_two_eq_zero_or_one (t + e) with par | par
    · have e1 : ext lo hi e t = hi t := by unfold ext; rw [ite_eq_left par]
      rw [e1] at h0
      rcases H.cls t (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, h' | ⟨t0, a0, h'⟩ | ⟨_, h'⟩⟩
      · right; left; exact st t ht (by rw [e1, ite_eq_left par]; linarith)
      · linarith
      · right; left; exact st t ht (by rw [e1, ite_eq_left par]; linarith)
      · by_cases hq : -a (t - 1) ≤ p
        · right; left; exact st t ht (by rw [e1, ite_eq_left par]; linarith)
        · right; right; exact ⟨t0, Or.inl ⟨par, not_le.1 hq, h'⟩⟩
      · left; exact ⟨par, h'⟩
    · have e1 : ext lo hi e t = -lo t := by unfold ext; rw [ite_eq_right (by omega)]
      rw [e1] at h0
      rcases H.cls t (by omega) with ⟨_, h⟩ | ⟨h, h' | ⟨t0, a0, h'⟩⟩ | ⟨h, _⟩
      · right; left; exact st t ht (by rw [e1, ite_eq_right (by omega)]; linarith)
      · right; left; exact st t ht (by rw [e1, ite_eq_right (by omega)]; linarith)
      · by_cases hq : a (t - 1) ≤ 1
        · right; left; exact st t ht (by rw [e1, ite_eq_right (by omega)]; linarith)
        · right; right; exact ⟨t0, Or.inr ⟨par, not_le.1 hq, h'⟩⟩
      · linarith
  induction t with
  | zero => intro ht h0; rcases base 0 ht h0 with h | h | ⟨h, _⟩; exacts [Or.inl h, Or.inr h, absurd h (by norm_num)]
  | succ t ih =>
    intro ht h0
    have ih := ih (by omega)
    obtain ⟨m1, m2⟩ := H.mem t (by omega)
    have hN := hn (t + 1)
    have go : ∀ v w : ℝ, v ≤ ext lo hi e t → 0 < v → ext lo hi e (t + 1) < (1 + n (t + 1)) * v + n (t + 1) * w →
        (if (t + 1 + e) % 2 = 0 then 1 else p) = w → ¬((t + e) % 2 = 0 ∧ a t ≤ 1) →
        ∃ r ≤ t + 1, ext lo hi e (t + 1) < Gr n p r e (t + 1) + (if (r + e) % 2 = 0 then p else 1) * prI n (r + 1) (t + 1 + 1) := fun v w h1 h2 h3 h4 h5 => by
      obtain ⟨r, hr, g1⟩ := (ih (by linarith)).resolve_left h5
      refine ⟨r, by omega, ?_⟩
      rw [Gr_succ n p r e t hr, h4, prI_succ n (r + 1) (t + 1) (by omega)]
      have g3 := mul_lt_mul_of_pos_left (h1.trans_lt g1) (by linarith : 0 < 1 + n (t + 1))
      linarith
    rcases base (t + 1) ht h0 with h | h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · right; rw [Nat.add_sub_cancel] at h
      rcases h with ⟨par, q1, q2⟩ | ⟨par, q1, q2⟩
      · have e1 : ext lo hi e (t + 1) = hi (t + 1) := by unfold ext; rw [ite_eq_left par]
        have e2 : ext lo hi e t = -lo t := by unfold ext; rw [ite_eq_right (by omega)]
        have hw := H.width (t + 1) (by omega) (-a t) 1 q1.le le_rfl (fun _ => by
          rw [Nat.add_sub_cancel]; exact ⟨by linarith, by linarith⟩)
        exact go (-a t) 1 (by rw [e2]; linarith) (by linarith) (by rw [e1]; linarith) (by rw [ite_eq_left par]) (fun h => by omega)
      · have e1 : ext lo hi e (t + 1) = -lo (t + 1) := by unfold ext; rw [ite_eq_right (by omega)]
        have e2 : ext lo hi e t = hi t := by unfold ext; rw [ite_eq_left (by omega)]
        have hw := H.width (t + 1) (by omega) p (a t) le_rfl q1.le (fun _ => by
          rw [Nat.add_sub_cancel]; exact ⟨by linarith, le_rfl⟩)
        exact go (a t) p (by rw [e2]; linarith) (by linarith) (by rw [e1]; linarith) (by rw [ite_eq_right (by omega)]) (fun h => by linarith [h.2])

/-! ### the arithmetic of the forms -/

theorem Pi_mul (r : ℕ) (hr : r ≤ l) : Pi n (l + 1) = Pi n r * (n r + 1) * Rr n l r := by
  unfold Pi Rr; rw [← prI_succ n 0 r (Nat.zero_le _)]
  exact (Finset.prod_Ico_consecutive _ (Nat.zero_le _) (by omega)).symm

theorem d_split (u v : ℕ) (hu : u % 2 = 0) (h : u ≤ v) :
    d n v = d n u * prI n u v + WSI n (fun j => if j % 2 = 0 then 0 else n j) u v + (if v % 2 = 1 then 1 else 0) := by
  induction v, h using Nat.le_induction with
  | base => rw [prI_self, WSI_empty, ite_eq_right (by omega)]; ring
  | succ v h ih =>
    rw [prI_succ n u v h, WSI_succ n _ u v h, show d n (v + 1) = (n v + 1) * d n v + (-1) ^ v from rfl, ih]
    rcases Nat.mod_two_eq_zero_or_one v with e | e
    · rw [Even.neg_one_pow (Nat.even_iff.2 e)]; simp [e, show (v + 1) % 2 = 1 by omega]; ring
    · rw [Odd.neg_one_pow (Nat.odd_iff.2 e)]; simp [e, show (v + 1) % 2 = 0 by omega]; ring

include hn in
theorem Pi_ge5 (k : ℕ) (h : 3 ≤ k) : 5 ≤ Pi n k := by
  have s : ∀ k, 0 ≤ Pi n k → 2 * Pi n k ≤ Pi n (k + 1) := fun k h => by
    unfold Pi at *; rw [prI_succ n 0 k (Nat.zero_le _)]; nlinarith [hn k]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + 1 + 1 := ⟨k - 3, by omega⟩
  have a := Pi_ge n hn (m + 1) (by omega)
  have b := s (m + 1) (by linarith); have c := s (m + 1 + 1) (by linarith); linarith

variable (ω : ℝ) (F : Forms n l ω)

include hn F in
/-- ω is above m (Π_L + d_L), 2 Π_L - 1 and 2 m + 1 (m = n_L) -/
theorem om_facts (hl : 1 ≤ l) : n (l + 1) * (Pi n (l + 1) + d n (l + 1)) ≤ ω ∧ 2 * Pi n (l + 1) - 1 ≤ ω ∧ 1 + 2 * n (l + 1) ≤ ω := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := S_facts n l hn 0 (Nat.zero_le _)
  have b0 := (F.mid 0 (Nat.zero_le _)).1
  have pm := Pi_mul n l 0 (Nat.zero_le _)
  have e0 : Pi n 0 = 1 := by simp [Pi, prI_self]
  have hm := hn (l + 1); have h0 := hn 0
  have hR : 2 ≤ Rr n l 0 := by linarith [s5 (by omega)]
  unfold Xr Yr c at b0
  rw [e0, show d n 0 = 0 from rfl] at b0; rw [e0] at pm
  have q1 : Rr n l 0 ≤ n 0 * Rr n l 0 := by nlinarith
  have q2 : 0 ≤ (n (l + 1) - 1) * (n 0 * Rr n l 0 - 2) := mul_nonneg (by linarith) (by linarith)
  have q3 : 0 ≤ (n (l + 1) - 1) * S1 n l 0 := mul_nonneg (by linarith) s1
  refine ⟨?_, ?_, ?_⟩
  · have hd := cd n l; have hc := (cd_bounds n hn l).1; have hc' := (cd_bounds n hn (l + 1)).1
    rcases Nat.mod_two_eq_zero_or_one (l + 1) with h | h
    · have := (F.last h).1; linarith
    · have := (F.main h).1
      have e1 : Pi n (l + 1) = Pi n l * (n l + 1) := prI_succ n 0 l (Nat.zero_le _)
      have e2 : d n (l + 1) = (n l + 1) * d n l + 1 := by
        rw [show d n (l + 1) = (n l + 1) * d n l + (-1) ^ l from rfl, Even.neg_one_pow (Nat.even_iff.2 (by omega))]
      rw [e1, e2]; linarith
  · rw [pm]; nlinarith
  · nlinarith

include hn hp0 hp1 H F in
set_option maxHeartbeats 2000000 in
/-- **no pattern of signs is possible** -/
theorem core (hl : 1 ≤ l) (i : ℕ) (hil : i ≤ l + 1) (hi1 : lo i ≤ 0) (hi2 : 0 ≤ hi i) (τ : ℕ) (hτ : τ ≤ l + 1) (hτ' : lo τ ≤ -ω)
    (hp : p = 0 ∨ ∃ τ ≤ l + 1, ω * p ≤ hi τ) : False := by
  have E := env n hn p hp0 hp1 _ lo hi a H
  obtain ⟨w2, w1, w3⟩ := om_facts n l hn ω F hl
  set m := n (l + 1) with hmdef
  have hm : 1 ≤ m := hn (l + 1)
  have hd := d_nonneg n hn (l + 1)
  have hc := (cd_bounds n hn (l + 1)).1
  have hcd := cd n (l + 1)
  have hD : Dl n p (l + 1) = (Pi n (l + 1) + d n (l + 1)) + c n (l + 1) * p := rfl
  have hω : 0 < ω := by linarith
  have hif : ∀ t, 0 ≤ (if t % 2 = 0 then 1 - p else 0) := fun t => by split_ifs <;> linarith
  -- the large negative value is at the last tier
  have hL : lo (l + 1) ≤ -ω := by
    rcases Nat.lt_or_eq_of_le hτ with h | rfl
    · exfalso
      have h1 := (E τ hτ).1
      have h2 := Dl_mono n hn p hp0 hp1 (τ + 1) (l + 1) h
      have : c n (l + 1) * p ≤ c n (l + 1) := mul_le_of_le_one_right (by linarith) hp1
      linarith
    · exact hτ'
  obtain ⟨s1, s2⟩ := spread n hn p hp0 hp1 _ lo hi a H (l + 1) le_rfl
  have hw := (neg_ext n hn p hp0 hp1 _ lo hi a H (l + 1) le_rfl _ s1 s2).1
  rw [← hmdef] at hw
  obtain ⟨m1, m2⟩ := H.mem l (by omega)
  have cl : 0 ≤ hi (l + 1) ∨ (-hi (l + 1) ≤ 1 ∨ -hi (l + 1) ≤ a l) := by
    rcases H.cls (l + 1) le_rfl with ⟨_, h⟩ | ⟨_, h | ⟨_, _, h⟩⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · linarith
  have wA : 1 < a l → hi (l + 1) - lo (l + 1) < m * (p + a l) := fun h =>
    H.width (l + 1) le_rfl p (a l) le_rfl h.le (fun _ => ⟨by rw [Nat.add_sub_cancel]; linarith, le_rfl⟩)
  have wB : a l ≤ 1 → hi (l + 1) - lo (l + 1) < m * (max (-a l) p + 1) := fun h =>
    H.width (l + 1) le_rfl _ 1 (le_max_right _ _) le_rfl (fun _ => ⟨by rw [Nat.add_sub_cancel]; have := le_max_left (-a l) p; linarith, h⟩)
  by_cases hA : 1 < a l ∧ i ≤ l
  · -- the forms Q_r
    obtain ⟨hA, hil'⟩ := hA
    have e0 : ext lo hi l l = hi l := by unfold ext; rw [ite_eq_left (by omega)]
    obtain ⟨r, hr, g1, g2⟩ := chain n l hn p hp0 hp1 lo hi a H i hi1 hi2 l l hil' le_rfl (by rw [e0]; linarith)
    rw [e0, Gr_top] at g1; simp only [Gr_top] at g2
    obtain ⟨q1, q2⟩ := F.mid r hr
    rw [← hmdef] at q1 q2
    obtain ⟨t1, t2, t3, t4, -⟩ := S_facts n l hn r hr
    have hcr := (cd_bounds n hn r).1; have hdr := d_nonneg n hn r; have hcdr := cd n r; have hnr := hn r
    have hX : 0 < Xr n l r := by
      have : 0 < n r * (Pi n r + d n r) * Rr n l r := by rw [← hcdr]; positivity
      unfold Xr; linarith
    have hY : 0 ≤ Yr n l r := by
      have : 0 ≤ n r * c n r * Rr n l r := by positivity
      unfold Yr; linarith
    have hY' : Yr n l r + 1 ≤ Pi n (l + 1) := by
      have k1 : n r * c n r * Rr n l r ≤ n r * Pi n r * Rr n l r := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)
      have k2 : Rr n l r ≤ Pi n r * Rr n l r := le_mul_of_one_le_left (by linarith) (by linarith)
      rw [Pi_mul n l r hr]; unfold Yr; linarith
    have k3 : m * (Yr n l r + 1) ≤ ω := by
      have := mul_le_mul_of_nonneg_left hY' (by linarith : 0 ≤ m)
      have := mul_nonneg (by linarith : 0 ≤ m) hd
      linarith
    have hw' := wA hA
    have g3 : m * (p + a l) < m * (p + (Xr n l r + Yr n l r * p)) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have hlast : ω < (m + 1) * Xr n l r + ((m + 1) * Yr n l r + m) * p := by
      rcases cl with h | h | h <;> linarith
    refine noSol ω (Xr n l r) (Yr n l r) ((m + 1) * Xr n l r) ((m + 1) * Yr n l r + m) p (by positivity) (by have := mul_pos (by linarith : 0 < m + 1) hX; linarith) (by linarith) ?_ hlast
    rcases hp with h | ⟨u, hu, h⟩
    · rw [h]; linarith
    · rcases Nat.lt_or_eq_of_le hu with hu | rfl
      · have := g2 u (by omega); linarith
      · exfalso
        have k4 := mul_le_mul_of_nonneg_right k3 hp0
        linarith
  · -- the last forms
    have hmain : ω < m * Dl n p (l + 1) := by
      by_cases hil' : i ≤ l
      · have hA' : a l ≤ 1 := by by_contra h; exact hA ⟨not_le.1 h, hil'⟩
        have b1 := (env_mixed n hn p hp0 hp1 _ lo hi a H i hi1 hi2 l hil' (by omega)).1
        have D3 := (Dl_low n hn p hp0 hp1 (l + 1)).2.1 (by omega)
        have hw' := wB hA'
        have : m * (max (-a l) p + 1) ≤ m * (Dl n p (l + 1) - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rcases max_cases (-a l) p with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
        rcases cl with h | h | h <;> linarith
      · have : i = l + 1 := by omega
        subst this; linarith
    have trick : ω * p ≤ hi (l + 1) → False := fun h => by
      have k1 : m * c n (l + 1) ≤ ω := by
        have := mul_nonneg (by linarith : 0 ≤ m) hd
        have := mul_le_mul_of_nonneg_left (by linarith : c n (l + 1) ≤ Pi n (l + 1)) (by linarith : 0 ≤ m)
        linarith
      have := mul_le_mul_of_nonneg_right k1 hp0
      rw [hD] at hw; linarith
    rcases Nat.mod_two_eq_zero_or_one (l + 1) with par | par
    · obtain ⟨q1, q2⟩ := F.last par
      rw [← hmdef] at q1 q2
      refine noSol ω (Pi n (l + 1) + d n (l + 1)) (c n (l + 1) - 1) (m * (Pi n (l + 1) + d n (l + 1))) (m * c n (l + 1)) p (by positivity) (by have := mul_pos (by linarith : 0 < m) (by linarith : 0 < Pi n (l + 1) + d n (l + 1)); linarith) (by linarith) ?_ (by rw [hD] at hmain; linarith)
      rcases hp with h | ⟨u, hu, h⟩
      · rw [h]; linarith
      · rcases Nat.lt_or_eq_of_le hu with hu | rfl
        · have h1 := (E u (by omega)).2
          have h2 := Dl_mono n hn p hp0 hp1 (u + 1) (l + 1) hu
          have := hif u
          rw [hD] at h2; linarith
        · exact (trick h).elim
    · have parl : l % 2 = 0 := by omega
      obtain ⟨q1, q2⟩ := F.main par
      rw [← hmdef] at q1 q2
      have hdl := d_nonneg n hn l
      have hcl := (cd_bounds n hn l).1
      have hcdl := cd n l
      have hN' := hn l
      have eD : Dl n p (l + 1) = (n l + 1) * Dl n p l + (1 - p) := Dl_even n p l parl
      have eD' : Dl n p l = (Pi n l + d n l) + c n l * p := rfl
      by_cases hu : p = 0 ∨ ∃ u < l, ω * p ≤ hi u
      · refine noSol ω (Pi n l + d n l) (c n l - 1) (m * ((n l + 1) * (Pi n l + d n l) + 1)) (m * ((n l + 1) * (c n l - 1) + n l)) p ?_ ?_ (by linarith) ?_ (by rw [eD, eD'] at hmain; linarith)
        · exact mul_nonneg (by linarith) (by nlinarith)
        · have : 0 < m * ((n l + 1) * (Pi n l + d n l) + 1) := mul_pos (by linarith) (by nlinarith)
          linarith
        · rcases hu with h | ⟨u, hu, h⟩
          · rw [h]; linarith
          · have h1 := (E u (by omega)).2
            have h2 := Dl_mono n hn p hp0 hp1 (u + 1) l hu
            have := hif u
            rw [eD'] at h2; linarith
      · push Not at hu
        obtain ⟨u, hu', h⟩ := hp.resolve_left hu.1
        have hu3 : u = l := by
          by_contra h'
          rcases Nat.lt_or_eq_of_le hu' with h2 | rfl
          · exact absurd h (not_le.2 (hu.2 u (by omega)))
          · exact trick h
        subst hu3
        by_cases hA' : a u ≤ 1
        · -- tier l is mixed
          have hw' := wB hA'
          have hlast : ω < 1 + m * (max (-a u) p + 1) := by rcases cl with h | h | h <;> linarith
          rcases max_cases (-a u) p with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hlast
          · obtain ⟨z1, z2⟩ := spread n hn p hp0 hp1 _ lo hi a H u (by omega)
            have hwl := (neg_ext n hn p hp0 hp1 _ lo hi a H u (by omega) _ z1 z2).1
            rw [eD'] at hwl
            have k1 : m * (-a u) ≤ m * (n u * ((Pi n u + d n u) + c n u * p) - ω * p) := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              linarith
            have k2 : n u * c n u ≤ ω := by
              have j1 : n u * c n u ≤ n u * (Pi n u + d n u) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
              have j2 : (n u + 1) * (Pi n u + d n u) + 1 ≤ m * ((n u + 1) * (Pi n u + d n u) + 1) := le_mul_of_one_le_left (add_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_one) hm
              linarith
            have k3 : 0 ≤ m * p * (ω - n u * c n u) := mul_nonneg (mul_nonneg (by linarith) hp0) (by linarith)
            have k4 : 1 ≤ m * (Pi n u + d n u) := one_le_mul_of_one_le_of_one_le hm (by linarith)
            linarith
          · have := mul_le_mul_of_nonneg_left hp1 (by linarith : 0 ≤ m)
            linarith
        · -- no mixed tier below: the chain adds its start value
          push Not at hA'
          have hil' : i = u + 1 := by by_contra h'; exact hA ⟨hA', by omega⟩
          subst hil'
          have e0 : ext lo hi u u = hi u := by unfold ext; rw [ite_eq_left (by omega)]
          obtain ⟨r, hr, g1⟩ := (chain' n u hn p hp0 hp1 lo hi a H u u le_rfl (by rw [e0]; linarith)).resolve_left (fun h => by linarith [h.2])
          rw [e0, Gr_top] at g1
          have hw' := wA hA'
          obtain ⟨q3, q4⟩ := F.mid r hr
          rw [← hmdef] at q3 q4
          obtain ⟨t1, t2, t3, t4, t5⟩ := S_facts n u hn r hr
          have hcr := (cd_bounds n hn r).1; have hdr := d_nonneg n hn r; have hcdr := cd n r; have hnr := hn r
          have hP1 : 1 ≤ Pi n r := by linarith
          have hQ : 1 ≤ n r * (Pi n r + d n r) := one_le_mul_of_one_le_of_one_le hnr (by linarith)
          have hX : 0 < Xr n u r := by
            have : 0 < n r * (Pi n r + d n r) * Rr n u r := by positivity
            unfold Xr; linarith
          have hY : 0 ≤ Yr n u r := by
            have : 0 ≤ n r * c n r * Rr n u r := by positivity
            unfold Yr; linarith
          -- the common end
          have fin : ∀ X Y : ℝ, 0 < X → 0 ≤ Y → hi u < X + Y * p → Y < ω → 0 ≤ ω ^ 2 - (Y + m * X) * ω - m * X → False := fun X Y hX hY h1 h2 h3 => by
            refine noSol ω X Y (m * X) (m * (Y + 1)) p (by positivity) h2 (by linarith) (by linarith) ?_
            have := mul_lt_mul_of_pos_left (show p + a u < p + (X + Y * p) by linarith) (by linarith : 0 < m)
            linarith
          have fin' : ∀ X Y : ℝ, 0 < X → 0 ≤ Y → hi u < X + Y * p → Y + m * X + 1 ≤ ω → False := fun X Y hX hY h1 h2 => by
            have : 0 < m * X := by positivity
            refine fin X Y hX hY h1 (by linarith) ?_
            have := mul_le_mul_of_nonneg_right h2 hω.le
            linarith
          rcases Nat.mod_two_eq_zero_or_one r with pr | pr
          · rw [ite_eq_left (by omega)] at g1
            have k1 : Rr n u r + 1 ≤ Xr n u r := by
              unfold Xr
              have : Rr n u r ≤ n r * (Pi n r + d n r) * Rr n u r := le_mul_of_one_le_left (by linarith) hQ
              rcases Nat.lt_or_eq_of_le hr with h' | rfl
              · linarith [t5 h']
              · have j1 := Pi_ge n hn r (by omega)
                have j2 : Rr n r r = 1 := prI_self n _
                have j3 : 2 ≤ n r * (Pi n r + d n r) := by nlinarith
                rw [j2]; linarith
            exact fin' (Xr n u r) (Yr n u r + Rr n u r) hX (by linarith) (by unfold Rr at *; linarith) (by linarith)
          · have hru : r < u := by omega
            rw [ite_eq_right (by omega)] at g1
            have g1 : hi u < (Xr n u r + Rr n u r) + Yr n u r * p := by unfold Rr at *; linarith
            have t5 := t5 hru
            by_cases r1 : r = 1
            · subst r1
              exact fin _ _ (by linarith) hY g1 (by have := mul_pos (by linarith : 0 < m + 1) hX; linarith) (F.extra par)
            · by_cases hbig : m ≤ n r * (Pi n r + d n r)
              · refine fin' _ _ (by linarith) hY g1 ?_
                have : m * Rr n u r + 1 ≤ Xr n u r := by
                  have := mul_le_mul_of_nonneg_right hbig (by linarith : 0 ≤ Rr n u r)
                  unfold Xr; linarith
                linarith
              · push Not at hbig
                refine fin' _ _ (by linarith) hY g1 ?_
                have P5 := Pi_ge5 n hn r (by omega)
                have j1 := Pi_mul n u r hr
                have j2 := d_split n (r + 1) (u + 1) (by omega) (by omega)
                have j3 : d n (r + 1) = (n r + 1) * d n r - 1 := by
                  rw [show d n (r + 1) = (n r + 1) * d n r + (-1) ^ r from rfl, Odd.neg_one_pow (Nat.odd_iff.2 pr)]; ring
                have j4 : WSI n (fun j => if j % 2 = 0 then 0 else n j) (r + 1) (u + 1) = S2 n u r := by unfold S2; rw [parl]
                rw [ite_eq_left par, j3, j4] at j2
                change _ = _ * Rr n u r + _ + _ at j2
                have j5 : Xr n u r + Rr n u r + 2 * Rr n u r ≤ Pi n (u + 1) + d n (u + 1) := by
                  rw [j1, j2]; unfold Xr
                  have : 0 ≤ (Pi n r + d n r - 5) * Rr n u r := mul_nonneg (by linarith) (by linarith)
                  linarith
                have j6 := mul_le_mul_of_nonneg_left j5 (by linarith : 0 ≤ m)
                have j7 : Yr n u r + 1 ≤ m * Rr n u r + Rr n u r := by
                  have : n r * c n r ≤ n r * (Pi n r + d n r) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
                  have := mul_le_mul_of_nonneg_right (this.trans hbig.le) (by linarith : 0 ≤ Rr n u r)
                  unfold Yr; linarith
                have j8 : Rr n u r ≤ m * Rr n u r := le_mul_of_one_le_left (by linarith) hm
                linarith
end
end EL.Env
