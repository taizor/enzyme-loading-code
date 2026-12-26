/-
  **The safe side of Theorem 25** (`S151`): every enzyme loaded at most 1/W* gives the stable sign.

  `stable_of_kernel` reduces the sign to: a tangent vector z with x z in the range of S and the balance of the fluxes is 0.
    1. Propagate.lean: every conservation law satisfies one of the rules (M), (E), (S), and some tier has both signs.
    2. The enzymes forced by (S) take values in [-α, β], and some tier reaches -ω β, some tier ω α (ω = W + 1).
    3. Envelope.lean, ShortCore.lean: the widths of the tiers and the forms of Theorem 25 leave only α = β = 0, hence z = 0.
-/
import EnzymeLoadingLean.CascadeBal
import EnzymeLoadingLean.ShortCore

set_option Elab.async false

namespace EL.Env
open Finset EL.Path

/-- the data before the normalization: the values forced by (S) lie in [-α, β] -/
structure Raw (n : ℕ → ℝ) (α β : ℝ) (L : ℕ) (lo hi a : ℕ → ℝ) : Prop where
  cls : ∀ t ≤ L, (lo t ≤ 0 ∧ 0 ≤ hi t) ∨
    (hi t < 0 ∧ (-hi t ≤ β ∨ (1 ≤ t ∧ 0 < a (t - 1) ∧ -hi t ≤ a (t - 1)) ∨ (t < L ∧ -α ≤ a t))) ∨
    (0 < lo t ∧ (lo t ≤ α ∨ (1 ≤ t ∧ a (t - 1) < 0 ∧ lo t ≤ -a (t - 1)) ∨ (t < L ∧ a t ≤ β)))
  mem : ∀ t ≤ L, lo t ≤ a t ∧ a t ≤ hi t
  width : ∀ t ≤ L, ∀ α' β' : ℝ, α ≤ α' → β ≤ β' → 0 < α' + β' → (1 ≤ t → -α' ≤ a (t - 1) ∧ a (t - 1) ≤ β') → hi t - lo t < n t * (α' + β')

/-- z → -z -/
theorem Raw.flip {n : ℕ → ℝ} {α β : ℝ} {L : ℕ} {lo hi a : ℕ → ℝ} (H : Raw n α β L lo hi a) : Raw n β α L (fun t => -hi t) (fun t => -lo t) (fun t => -a t) where
  cls t ht := by
    simp only [neg_neg]
    rcases H.cls t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> linarith
    · right; right; refine ⟨by linarith, ?_⟩
      rcases h2 with h | ⟨h, h', h''⟩ | ⟨h, h'⟩
      · left; linarith
      · right; left; exact ⟨h, by linarith, by linarith⟩
      · right; right; exact ⟨h, by linarith⟩
    · right; left; refine ⟨by linarith, ?_⟩
      rcases h2 with h | ⟨h, h', h''⟩ | ⟨h, h'⟩
      · left; linarith
      · right; left; exact ⟨h, by linarith, by linarith⟩
      · right; right; exact ⟨h, by linarith⟩
  mem t ht := by have := H.mem t ht; constructor <;> linarith [this.1, this.2]
  width t ht α' β' h1 h2 h3 h4 := by
    have := H.width t ht β' α' h2 h1 (by linarith) (fun h => by have := h4 h; constructor <;> linarith [this.1, this.2])
    rw [add_comm α' β']; linarith

/-- division by β -/
theorem Raw.norm {n : ℕ → ℝ} {α β : ℝ} {L : ℕ} {lo hi a : ℕ → ℝ} (H : Raw n α β L lo hi a) (hβ : 0 < β) (hα : 0 ≤ α) (hαβ : α ≤ β) :
    Data n (α / β) L (fun t => lo t / β) (fun t => hi t / β) (fun t => a t / β) where
  cls t ht := by
    have d1 : ∀ x : ℝ, -(x / β) = -x / β := fun x => (neg_div β x).symm
    unfold Cls; simp only [d1]
    rcases H.cls t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨div_nonpos_of_nonpos_of_nonneg h1 hβ.le, div_nonneg h2 hβ.le⟩
    · right; left; refine ⟨div_neg_of_neg_of_pos h1 hβ, ?_⟩
      rcases h2 with h | ⟨h, h', h''⟩ | ⟨h, h'⟩
      · left; rw [div_le_one hβ]; exact h
      · right; exact ⟨h, div_pos h' hβ, div_le_div_of_nonneg_right h'' hβ.le⟩
      · left; rw [div_le_one hβ]
        linarith [(H.mem t ht).2]
    · right; right; refine ⟨div_pos h1 hβ, ?_⟩
      rcases h2 with h | ⟨h, h', h''⟩ | ⟨h, h'⟩
      · left; exact div_le_div_of_nonneg_right h hβ.le
      · right; left; exact ⟨h, div_neg_of_neg_of_pos h' hβ, div_le_div_of_nonneg_right h'' hβ.le⟩
      · right; right; exact ⟨h, by rw [div_le_one hβ]; exact h'⟩
  mem t ht := ⟨div_le_div_of_nonneg_right (H.mem t ht).1 hβ.le, div_le_div_of_nonneg_right (H.mem t ht).2 hβ.le⟩
  width t ht α' β' h1 h2 h3 := by
    have e : ∀ x : ℝ, x / β * β = x := fun x => div_mul_cancel₀ x hβ.ne'
    have a1 : α ≤ α' * β := by rw [div_le_iff₀ hβ] at h1; exact h1
    have a2 : β ≤ β' * β := by nlinarith
    have := H.width t ht (α' * β) (β' * β) a1 a2 (by linarith) (fun h => by
      obtain ⟨p, q⟩ := h3 h
      rw [le_div_iff₀ hβ] at p; rw [div_le_iff₀ hβ] at q; constructor <;> linarith)
    rw [← sub_div, div_lt_iff₀ hβ]; linarith

/-- **the forms leave only α = β = 0** -/
theorem no_raw (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (l : ℕ) (hl : 1 ≤ l) (ω : ℝ) (F : Forms n l ω) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (lo hi a : ℕ → ℝ)
    (H : Raw n α β (l + 1) lo hi a) (hi0 : ∃ i ≤ l + 1, lo i ≤ 0 ∧ 0 ≤ hi i) (h1 : β = 0 ∨ ∃ t ≤ l + 1, lo t ≤ -(ω * β)) (h2 : α = 0 ∨ ∃ t ≤ l + 1, ω * α ≤ hi t) :
    α = 0 ∧ β = 0 := by
  have key : ∀ (α β : ℝ), 0 ≤ α → α ≤ β → ∀ lo hi a : ℕ → ℝ, Raw n α β (l + 1) lo hi a → (∃ i ≤ l + 1, lo i ≤ 0 ∧ 0 ≤ hi i) →
      (β = 0 ∨ ∃ t ≤ l + 1, lo t ≤ -(ω * β)) → (α = 0 ∨ ∃ t ≤ l + 1, ω * α ≤ hi t) → β = 0 := by
    intro α β hα hαβ lo hi a H hi0 h1 h2
    by_contra hne
    have hβ : 0 < β := lt_of_le_of_ne (hα.trans hαβ) (Ne.symm hne)
    obtain ⟨i, hi, i1, i2⟩ := hi0
    obtain ⟨t, ht, t1⟩ := h1.resolve_left hne
    refine core n l hn (α / β) (div_nonneg hα hβ.le) ((div_le_one hβ).2 hαβ) _ _ _ (H.norm hβ hα hαβ) ω F hl i hi (div_nonpos_of_nonpos_of_nonneg i1 hβ.le) (div_nonneg i2 hβ.le) t ht ?_ ?_
    · rw [div_le_iff₀ hβ]; linarith
    · rcases h2 with h | ⟨u, hu, u1⟩
      · left; rw [h, zero_div]
      · right; exact ⟨u, hu, by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right u1 hβ.le⟩
  rcases le_total α β with h | h
  · have := key α β hα h lo hi a H hi0 h1 h2; exact ⟨le_antisymm (by linarith) hα, this⟩
  · have := key β α hβ h _ _ _ H.flip (by obtain ⟨i, hi, i1, i2⟩ := hi0; exact ⟨i, hi, by linarith, by linarith⟩)
      (by rcases h2 with h | ⟨t, ht, h⟩; exacts [Or.inl h, Or.inr ⟨t, ht, by linarith⟩])
      (by rcases h1 with h | ⟨t, ht, h⟩; exacts [Or.inl h, Or.inr ⟨t, ht, by linarith⟩])
    exact ⟨this, le_antisymm (by linarith) hβ⟩
end EL.Env

namespace EL.Propag
open Finset EL.Env

section
variable (l : ℕ) (hl : 1 ≤ l) (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ) (hW : 0 < W) (hF : Forms (fun u => (N u : ℝ)) l (W + 1))
  (xF : ℕ → ℕ → ℝ) (xC : ℕ → ℕ → ℕ → ℝ) (xK xP : ℝ) (zF : ℕ → ℕ → ℝ) (zC : ℕ → ℕ → ℕ → ℝ) (zK zP : ℝ)
  (hxF : ∀ t ≤ l + 1, ∀ k ≤ N t, 0 < xF t k) (hxC : ∀ t ≤ l + 1, ∀ i < N t, ∀ r < 3, 0 < xC t i r)
  (hstep : ∀ t ≤ l + 1, ∀ i < N t, ∀ α β : ℝ, 0 < α + β → (-α ≤ zK ∧ zK ≤ β) → (-α ≤ zP ∧ zP ≤ β) →
    (1 ≤ t → -α ≤ zF (t - 1) (N (t - 1)) ∧ zF (t - 1) (N (t - 1)) ≤ β) → |zF t (i + 1) - zF t i| < α + β)
  (hcpx : ∀ t ≤ l + 1, ∀ i < N t, ∀ r < 3, (t = 0 → r ≠ 0) → ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
    zC t i r = (1 - θ) * zF t i + θ * zF t (i + 1) + zE N zF zK zP t r)
  (hlU : ∀ t < l + 1, W * ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0 ≤ xF t (N t))
  (hlK : W * ∑ t ∈ range (l + 1 + 1), ∑ i ∈ range (N t), xC t i 1 ≤ xK)
  (hlP : W * ∑ t ∈ range (l + 1 + 1), ∑ i ∈ range (N t), xC t i 2 ≤ xP)
  (hT : ∀ t ≤ l + 1, ∑ k ∈ range (N t + 1), xF t k * zF t k + ∑ i ∈ range (N t), ((if t = 0 then 0 else xC t i 0 * zC t i 0) + xC t i 1 * zC t i 1 + xC t i 2 * zC t i 2) +
    (if t = l + 1 then 0 else ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0 * zC (t + 1) i 0) = 0)
  (hK : xK * zK + ∑ t ∈ range (l + 1 + 1), ∑ i ∈ range (N t), xC t i 1 * zC t i 1 = 0)
  (hP : xP * zP + ∑ t ∈ range (l + 1 + 1), ∑ i ∈ range (N t), xC t i 2 * zC t i 2 = 0)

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

include hl hN hW hF hxF hxC hstep hcpx hlU hlK hlP hT hK hP in
/-- **the tangent vector is zero** -/
theorem kernel : zK = 0 ∧ zP = 0 ∧ (∀ t ≤ l + 1, ∀ k ≤ N t, zF t k = 0) ∧
    ∀ t ≤ l + 1, ∀ i < N t, ∀ r < 3, (t = 0 → r ≠ 0) → zC t i r = 0 := by
  -- the extremes of the tiers
  have hmin : ∀ t, ∃ k ≤ N t, ∀ j ≤ N t, zF t k ≤ zF t j := fun t => by
    obtain ⟨k, hk, h⟩ := Finset.exists_min_image (range (N t + 1)) (zF t) ⟨0, by simp⟩
    exact ⟨k, by have := mem_range.1 hk; omega, fun j hj => h j (mem_range.2 (by omega))⟩
  have hmax : ∀ t, ∃ k ≤ N t, ∀ j ≤ N t, zF t j ≤ zF t k := fun t => by
    obtain ⟨k, hk, h⟩ := Finset.exists_max_image (range (N t + 1)) (zF t) ⟨0, by simp⟩
    exact ⟨k, by have := mem_range.1 hk; omega, fun j hj => h j (mem_range.2 (by omega))⟩
  choose kl hkl hlo using hmin
  choose kh hkh hhi using hmax
  let lo : ℕ → ℝ := fun t => zF t (kl t)
  let hi : ℕ → ℝ := fun t => zF t (kh t)
  let a : ℕ → ℝ := fun t => zF t (N t)
  have hlh : ∀ t ≤ l + 1, ∀ k ≤ N t, lo t ≤ zF t k ∧ zF t k ≤ hi t := fun t _ k hk => ⟨hlo t k hk, hhi t k hk⟩
  have prop := propagate (l + 1) N hN W hW xF xC xK xP zF zC zK zP lo hi hxF hxC hlh hcpx hlU hlK hlP hT hK hP
  -- some tier has both signs
  have hmix : ∃ i ≤ l + 1, lo i ≤ 0 ∧ 0 ≤ hi i := by
    by_contra h
    push Not at h
    refine (prop False False (fun _ => False) ⟨fun t ht h1 h2 => absurd h2 (not_le.2 (h t ht h1)), fun t _ r _ _ h _ => ?_, fun _ _ _ _ _ h _ => h.elim⟩).1
    simp [cE] at h
  -- the rule (S)
  let Sp : ℝ → Prop := fun z => ∃ t ≤ l + 1, (0 ≤ z ∧ lo t ≤ -((W + 1) * z)) ∨ (z ≤ 0 ∧ -((W + 1) * z) ≤ hi t)
  obtain ⟨sK, sP, sT⟩ := prop (Sp zK) (Sp zP) (fun t => (lo t ≤ 0 ∧ 0 ≤ hi t) ∨ (∃ r < 3, (t = 0 → r ≠ 0) ∧
      ((hi t < 0 ∧ 0 < zE N zF zK zP t r ∧ -hi t ≤ zE N zF zK zP t r) ∨ (0 < lo t ∧ zE N zF zK zP t r < 0 ∧ lo t ≤ -zE N zF zK zP t r))) ∨ (t < l + 1 ∧ Sp (a t)))
    ⟨fun t _ h1 h2 => Or.inl ⟨h1, h2⟩, fun t _ r hr h0 _ h => Or.inr (Or.inl ⟨r, hr, h0, h⟩), fun t ht r hr h0 _ h => by
      by_cases r0 : r = 0
      · subst r0
        have : t ≠ 0 := fun h => h0 h rfl
        simp only [cE, ite_true]; exact Or.inr (Or.inr ⟨by omega, t, ht, by simpa [zE] using h⟩)
      · by_cases r1 : r = 1
        · subst r1; simp only [cE]; norm_num; exact ⟨t, ht, by simpa [zE] using h⟩
        · have : r = 2 := by omega
          subst this; simp only [cE]; norm_num; exact ⟨t, ht, by simpa [zE] using h⟩⟩
  -- the values forced by (S)
  classical
  let V : Finset ℝ := insert zK (insert zP (((range (l + 1)).filter (fun t => Sp (a t))).image a))
  have hVS : ∀ v ∈ V, Sp v := by
    intro v hv
    simp only [V, mem_insert, mem_image, mem_filter] at hv
    rcases hv with rfl | rfl | ⟨t, ⟨_, h⟩, rfl⟩ <;> assumption
  have hVne : V.Nonempty := ⟨zK, mem_insert_self _ _⟩
  let β := max (V.max' hVne) 0
  let α := max (-(V.min' hVne)) 0
  have hVb : ∀ v ∈ V, -α ≤ v ∧ v ≤ β := fun v hv => by
    have h1 := V.min'_le v hv; have h2 := V.le_max' v hv
    have h3 := le_max_left (-(V.min' hVne)) 0
    exact ⟨by linarith, h2.trans (le_max_left _ _)⟩
  have bK := hVb zK (mem_insert_self _ _)
  have bP := hVb zP (mem_insert_of_mem (mem_insert_self _ _))
  have ba : ∀ t < l + 1, Sp (a t) → -α ≤ a t ∧ a t ≤ β := fun t ht h =>
    hVb _ (mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨t, mem_filter.2 ⟨mem_range.2 ht, h⟩, rfl⟩)))
  have hraw : Raw (fun u => (N u : ℝ)) α β (l + 1) lo hi a := by
    refine ⟨fun t ht => ?_, fun t ht => hlh t ht _ le_rfl, fun t ht α' β' h1 h2 h3 h4 => ?_⟩
    · rcases sT t ht with h | ⟨r, hr, h0, h⟩ | ⟨h, h'⟩
      · exact Or.inl h
      · have hz : (r = 0 ∧ 1 ≤ t ∧ zE N zF zK zP t r = a (t - 1)) ∨ (-α ≤ zE N zF zK zP t r ∧ zE N zF zK zP t r ≤ β) := by
          by_cases r0 : r = 0
          · subst r0; left; exact ⟨rfl, Nat.one_le_iff_ne_zero.2 (fun h => h0 h rfl), by simp [zE, a]⟩
          · right; by_cases r1 : r = 1
            · subst r1; simpa [zE] using bK
            · simpa [zE, r0, r1] using bP
        rcases h with ⟨p, q, s⟩ | ⟨p, q, s⟩
        · right; left; refine ⟨p, ?_⟩
          rcases hz with ⟨_, h1, e⟩ | ⟨_, h2⟩
          · right; left; rw [e] at q s; exact ⟨h1, q, s⟩
          · left; linarith
        · right; right; refine ⟨p, ?_⟩
          rcases hz with ⟨_, h1, e⟩ | ⟨h2, _⟩
          · right; left; rw [e] at q s; exact ⟨h1, q, s⟩
          · left; linarith
      · obtain ⟨b1, b2⟩ := ba t h h'
        by_cases p1 : hi t < 0
        · right; left; exact ⟨p1, Or.inr (Or.inr ⟨h, b1⟩)⟩
        · by_cases p2 : 0 < lo t
          · right; right; exact ⟨p2, Or.inr (Or.inr ⟨h, b2⟩)⟩
          · left; exact ⟨not_lt.1 p2, not_lt.1 p1⟩
    · exact path_lt (zF t) (N t) (hN t) _ h3 (fun i hi' => hstep t ht i hi' α' β' h3 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h4) _ _ (hkl t) (hkh t)
  have hβ0 : β = 0 ∨ ∃ t ≤ l + 1, lo t ≤ -((W + 1) * β) := by
    rcases le_or_gt (V.max' hVne) 0 with h | h
    · left; exact max_eq_right h
    · right; obtain ⟨t, ht, h'⟩ := hVS _ (V.max'_mem hVne)
      refine ⟨t, ht, ?_⟩
      rw [show β = V.max' hVne from max_eq_left h.le]
      rcases h' with h' | h'
      · exact h'.2
      · linarith [h'.1]
  have hα0 : α = 0 ∨ ∃ t ≤ l + 1, (W + 1) * α ≤ hi t := by
    rcases le_or_gt 0 (V.min' hVne) with h | h
    · left; exact max_eq_right (by linarith)
    · right; obtain ⟨t, ht, h'⟩ := hVS _ (V.min'_mem hVne)
      refine ⟨t, ht, ?_⟩
      rw [show α = -V.min' hVne from max_eq_left (by linarith)]
      rcases h' with h' | h'
      · linarith [h'.1]
      · linarith [h'.2]
  obtain ⟨e1, e2⟩ := no_raw (fun u => (N u : ℝ)) (fun u => by exact_mod_cast hN u) l hl (W + 1) hF α β (le_max_right _ _) (le_max_right _ _) lo hi a hraw hmix hβ0 hα0
  rw [e1, e2] at bK bP ba hraw
  have zK0 : zK = 0 := le_antisymm bK.2 (by linarith [bK.1])
  have zP0 : zP = 0 := le_antisymm bP.2 (by linarith [bP.1])
  -- all tiers are zero, from below
  have hall : ∀ t ≤ l + 1, lo t = 0 ∧ hi t = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      have ha : 1 ≤ t → a (t - 1) = 0 := fun h => by
        obtain ⟨p, q⟩ := ih (t - 1) (by omega) (by omega)
        obtain ⟨u, v⟩ := hraw.mem (t - 1) (by omega)
        linarith
      have hle : hi t ≤ lo t := by
        by_contra hc
        push Not at hc
        have hNt : (1 : ℝ) ≤ N t := by exact_mod_cast hN t
        have hpos : 0 < (hi t - lo t) / N t := div_pos (by linarith) (by linarith)
        have := hraw.width t ht ((hi t - lo t) / N t) 0 hpos.le le_rfl (by linarith) (fun h => by rw [ha h]; constructor <;> linarith)
        rw [add_zero, mul_div_cancel₀ _ (by linarith : (N t : ℝ) ≠ 0)] at this
        exact lt_irrefl _ this
      obtain ⟨u, v⟩ := hraw.mem t ht
      rcases hraw.cls t ht with ⟨p, q⟩ | ⟨p, q | ⟨h, q, _⟩ | ⟨h, q⟩⟩ | ⟨p, q | ⟨h, q, _⟩ | ⟨h, q⟩⟩
      · constructor <;> linarith
      · linarith
      · rw [ha h] at q; linarith
      · linarith
      · linarith
      · rw [ha h] at q; linarith
      · linarith
  have hz : ∀ t ≤ l + 1, ∀ k ≤ N t, zF t k = 0 := fun t ht k hk => by
    obtain ⟨p, q⟩ := hall t ht
    obtain ⟨u, v⟩ := hlh t ht k hk
    linarith
  refine ⟨zK0, zP0, hz, fun t ht i hi' r hr h0 => ?_⟩
  obtain ⟨θ, _, _, e⟩ := hcpx t ht i hi' r hr h0
  have : zE N zF zK zP t r = 0 := by
    unfold zE; split_ifs
    · exact hz _ (by omega) _ le_rfl
    · exact zK0
    · exact zP0
  rw [e, hz t ht i hi'.le, hz t ht (i + 1) hi', this]; ring
end
end EL.Propag

namespace EL.Cascade
open Finset EL.Network EL.Propag EL.Path

/-- W* ≥ 2 n_0 - 1 -/
theorem Wst_ge (T : ℕ) (n : ℕ → ℕ) (hT : 3 ≤ T) (hn : ∀ u, 1 ≤ n u) : 2 * (n 0 : ℝ) - 1 ≤ Wst T n := by
  obtain ⟨l, rfl⟩ : ∃ l, T = l + 2 := ⟨T - 2, by omega⟩
  exact EL.Env.WstarT_ge (fun u => (n u : ℝ)) l (fun u => by exact_mod_cast hn u) (by omega)

/-- **Theorem S151, written out**: K, P and every top form but the last loaded at most 1/W* -/
theorem S151_net (T : ℕ) (n : ℕ → ℕ) (hT : 3 ≤ T) (hn : ∀ u, 1 ≤ n u) (k : Reaction T n → ℝ) (x : Species T n → ℝ)
    (hss : (net T n).PosSteadyState k x)
    (hload : ∀ E ∈ enzymes T n, loading x E ((univ.filter (fun c => enz c = E)).image .C) ≤ 1 / Wst T n) :
    StableSign ((net T n).jac k x) (net T n).rank := by
  obtain ⟨hk, hx, hst⟩ := hss
  have hWpos : 0 < Wst T n := by
    have h1 := Wst_ge T n hT hn
    have h2 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
    linarith
  obtain ⟨l, rfl⟩ : ∃ l, T = l + 1 + 1 := ⟨T - 2, by omega⟩
  have hF := EL.Env.forms_of_ge (fun u => (n u : ℝ)) l (fun u => by exact_mod_cast hn u) (by omega) (Wst (l + 1 + 1) n) le_rfl
  generalize Wst (l + 1 + 1) n = W at hload hWpos hF
  rw [jac_eq]
  refine stable_of_kernel (net (l + 1 + 1) n) rev rev_rev lhs_rev x hx _ (fun r => ?_) hst ?_
  · exact mul_pos (hk r) (Finset.prod_pos (fun s _ => pow_pos (hx s) _))
  intro w hw hws z y h1 h2
  -- the tangent flux
  set g : Reaction (l + 1 + 1) n → ℝ := fun r => w r * ∑ t, ((net (l + 1 + 1) n).reactant r t : ℝ) * z t with hg
  have hgv : ∀ r, g r = w r * ((lhs r).map z).sum := by
    intro r; rw [← sum_count]; simp only [hg]; congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hroute : ∀ t i r, (⟨t, i, r⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ cset (l + 1 + 1) n →
      (∃ φ β : ℝ, 0 < φ ∧ 0 < β ∧ atR w 0 t i r - atR w 1 t i r = φ - β ∧
        atR g 0 t i r - atR g 1 t i r = (φ - β) * zE n (atF 0 z) (z .K) (z .P) t r + φ * atF 0 z t i - β * atF 0 z t (i + 1)) ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ atC 0 z t i r = (1 - θ) * atF 0 z t i + θ * atF 0 z t (i + 1) + zE n (atF 0 z) (z .K) (z .P) t r := by
    intro t i r hc
    let c : cset (l + 1 + 1) n := ⟨⟨t, i, r⟩, hc⟩
    have b1 := bal_cpx w hws c
    have b2 := bal_cpx g h1 c
    simp only [hgv] at b2
    simp [lhs] at b2
    rw [enz_eq 0 z c, low_eq 0 z c, high_eq 0 z c, ← atC_eq 0 z c] at b2
    have := route_step (w (c, 0)) (w (c, 1)) (w (c, 2)) (w (c, 3)) _ _ _ _ (hw _) (hw _) (hw _) (hw _) b1 b2
    have e0 : g (c, 0) = w (c, 0) * (zE n (atF 0 z) (z .K) (z .P) t r + atF 0 z t i) := by
      rw [hgv]; simp [lhs]; rw [enz_eq 0 z c, low_eq 0 z c]; exact Or.inl rfl
    have e1 : g (c, 1) = w (c, 1) * atC 0 z t i r := by
      rw [hgv]; simp [lhs]; exact Or.inl (atC_eq 0 z c).symm
    have a0 := atR_eq w 0 c; have a1 := atR_eq w 1 c; have a2 := atR_eq g 0 c; have a3 := atR_eq g 1 c
    simp only [c] at a0 a1 a2 a3 this e0 e1
    rw [a0, a1, a2, a3, e0, e1]; exact this
  have hu := fun (ψ : Species (l + 1 + 1) n → ℝ) a b => law ψ a b (fun s => x s * z s) y h2
  have hxF : ∀ t k, 0 < atF 1 x t k := fun t k => by unfold atF; split_ifs <;> first | exact hx _ | exact one_pos
  have hxC : ∀ t i r, 0 < atC 1 x t i r := fun t i r => by unfold atC; split_ifs <;> first | exact hx _ | exact one_pos
  have hr3 : ∀ c : cset (l + 1 + 1) n, c.1.2.2 < 3 ∧ (c.1.1 = 0 → c.1.2.2 ≠ 0) := fun c => (mem_cset.1 c.2).2.2
  obtain ⟨k1, k2, k3, k4⟩ := kernel l (by omega) n hn W hWpos hF (atF 1 x) (atC 1 x) (x .K) (x .P) (atF 0 z) (atC 0 z) (z .K) (z .P)
    (fun t _ k _ => hxF t k) (fun t _ i _ r _ => hxC t i r)
    (by
      intro t ht i hi α β hS bK bP ba
      have r1 := bal_rung w hws t i (by omega) hi
      have r2 := bal_rung g h1 t i (by omega) hi
      obtain ⟨⟨φ1, β1, p1, q1, s1, u1⟩, -⟩ := hroute t i 1 (mem_cset.2 ⟨by omega, hi, by norm_num, by norm_num⟩)
      obtain ⟨⟨φ2, β2, p2, q2, s2, u2⟩, -⟩ := hroute t i 2 (mem_cset.2 ⟨by omega, hi, by norm_num, by norm_num⟩)
      rw [s1, s2] at r1; rw [u1, u2] at r2
      by_cases h : t = 0
      · simp only [h, ite_true] at r1 r2 ⊢
        exact rung_lt φ1 β1 0 0 φ2 β2 (z .K) (z .P) (z .P) (atF 0 z 0 i) (atF 0 z 0 (i + 1)) α β p1.le q1.le le_rfl le_rfl p2 q2
          (by linarith) (by simp only [zE] at r2; norm_num at r2; linarith) hS bK bP bP
      · obtain ⟨⟨φ0, β0, p0, q0, s0, u0⟩, -⟩ := hroute t i 0 (mem_cset.2 ⟨by omega, hi, by norm_num, fun h' => absurd h' h⟩)
        simp only [h, ite_false] at r1 r2 ⊢
        rw [s0] at r1; rw [u0] at r2
        exact rung_lt φ0 β0 φ1 β1 φ2 β2 _ (z .K) (z .P) _ _ α β p0.le q0.le p1.le q1.le p2 q2 r1 (by simpa [zE] using r2) hS (ba (by omega)) bK bP)
    (fun t ht i hi r hr h0 => (hroute t i r (mem_cset.2 ⟨by omega, hi, hr, h0⟩)).2)
    (by
      intro t ht
      have hm : (⟨t, n t⟩ : Σ _ : ℕ, ℕ) ∈ fset (l + 1 + 1) n := mem_fset.2 ⟨by omega, le_rfl⟩
      have h := load_le x (.F ⟨_, hm⟩) W hWpos (hx _) (hload (.F ⟨_, hm⟩) (by simp [enzymes]; omega)) (fun t' _ r => r = 0 ∧ t' = t + 1) (by
        intro c
        obtain ⟨-, h0⟩ := hr3 c
        unfold enz
        constructor
        · intro h
          split_ifs at h with h3
          have := congrArg (fun s : Species (l + 1 + 1) n => match s with | .F p => p.1.1 | _ => 0) h
          simp at this
          exact ⟨h3, by have := fun h' => h0 h' h3; omega⟩
        · rintro ⟨h3, h4⟩
          rw [ite_eq_left h3]; congr 2; simp [h4])
      rw [← atF_eq 1 x ⟨_, hm⟩] at h
      refine le_trans (le_of_eq ?_) h
      have e : ∀ t' ∈ range (l + 1 + 1), ∑ i ∈ range (n t'), ((if t' = 0 then 0 else if (0 : ℕ) = 0 ∧ t' = t + 1 then atC 1 x t' i 0 else 0) +
          (if (1 : ℕ) = 0 ∧ t' = t + 1 then atC 1 x t' i 1 else 0) + (if (2 : ℕ) = 0 ∧ t' = t + 1 then atC 1 x t' i 2 else 0)) =
          if t' = t + 1 then ∑ i ∈ range (n t'), atC 1 x t' i 0 else 0 := by
        intro t' _
        by_cases b : t' = t + 1
        · subst b; simp
        · simp [b]
      rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' (range (l + 1 + 1)) (t + 1), ite_eq_left (mem_range.2 (by omega))])
    (by
      refine le_trans (le_of_eq ?_) (load_le x .K W hWpos (hx _) (hload .K (by simp [enzymes])) (fun _ _ r => r = 1) (by
        intro c; unfold enz; split_ifs with h3 h4
        · simp [h3]
        · simp [h4]
        · simp [h4]))
      simp)
    (by
      refine le_trans (le_of_eq ?_) (load_le x .P W hWpos (hx _) (hload .P (by simp [enzymes])) (fun _ _ r => r = 2) (by
        intro c
        obtain ⟨h5, -⟩ := hr3 c
        unfold enz; split_ifs with h3 h4
        · simp [h3]
        · simp [h4]
        · simp; omega))
      simp)
    (by
      intro t ht
      have h := hu (mk 0 0 (fun t' _ => if t' = t then 1 else 0) (fun t' _ r => (if t' = t then 1 else 0) + if r = 0 ∧ t' = t + 1 then 1 else 0))
        (fun c => by
          obtain ⟨h5, h6⟩ := hr3 c
          rw [mk_enz]; simp only [mk, lowF, zE]
          split_ifs <;> first | (exfalso; omega) | norm_num)
        (fun c => by
          obtain ⟨h5, h6⟩ := hr3 c
          rw [mk_enz]; simp only [mk, highF, zE]
          split_ifs <;> first | (exfalso; omega) | norm_num)
      rw [sum_mk 0] at h
      simp only [atF_mul, atC_mul, zero_mul, zero_add] at h
      have e1 : ∑ t' ∈ range (l + 1 + 1), ∑ k ∈ range (n t' + 1), (if t' = t then (1 : ℝ) else 0) * (atF 1 x t' k * atF 0 z t' k) =
          ∑ k ∈ range (n t + 1), atF 1 x t k * atF 0 z t k := by
        rw [Finset.sum_eq_single t (fun t' _ h' => by simp [h']) (fun h' => absurd (mem_range.2 (by omega)) h')]; simp
      have e2 : ∑ t' ∈ range (l + 1 + 1), ∑ i ∈ range (n t'), ((if t' = 0 then 0 else ((if t' = t then (1 : ℝ) else 0) + if (0 : ℕ) = 0 ∧ t' = t + 1 then 1 else 0) * (atC 1 x t' i 0 * atC 0 z t' i 0)) +
            ((if t' = t then 1 else 0) + if (1 : ℕ) = 0 ∧ t' = t + 1 then 1 else 0) * (atC 1 x t' i 1 * atC 0 z t' i 1) +
            ((if t' = t then 1 else 0) + if (2 : ℕ) = 0 ∧ t' = t + 1 then 1 else 0) * (atC 1 x t' i 2 * atC 0 z t' i 2)) =
          ∑ t' ∈ range (l + 1 + 1), (if t' = t then ∑ i ∈ range (n t'), ((if t' = 0 then 0 else atC 1 x t' i 0 * atC 0 z t' i 0) + atC 1 x t' i 1 * atC 0 z t' i 1 + atC 1 x t' i 2 * atC 0 z t' i 2) else 0) +
          ∑ t' ∈ range (l + 1 + 1), (if t' = t + 1 then ∑ i ∈ range (n t'), atC 1 x t' i 0 * atC 0 z t' i 0 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t' _ => ?_)
        by_cases a : t' = t
        · subst a; simp
        · by_cases b : t' = t + 1
          · subst b; simp
          · simp [a, b]
      simp only [true_and] at e2 h
      rw [e1, e2, Finset.sum_ite_eq' (range (l + 1 + 1)) t, Finset.sum_ite_eq' (range (l + 1 + 1)) (t + 1), ite_eq_left (mem_range.2 (by omega))] at h
      by_cases hL : t = (l + 1)
      · rw [ite_eq_right (by rw [mem_range]; omega)] at h
        rw [ite_eq_left hL]; linarith
      · rw [ite_eq_left (mem_range.2 (by omega))] at h
        rw [ite_eq_right hL]; linarith)
    (by
      have h := hu (mk 1 0 (fun _ _ => 0) (fun _ _ r => if r = 1 then 1 else 0))
        (fun c => by rw [mk_enz]; simp only [mk, lowF, zE]; split_ifs <;> first | (exfalso; omega) | norm_num)
        (fun c => by rw [mk_enz]; simp only [mk, highF, zE]; split_ifs <;> first | (exfalso; omega) | norm_num)
      rw [sum_mk 0] at h
      simpa [atF_mul, atC_mul] using h)
    (by
      have h := hu (mk 0 1 (fun _ _ => 0) (fun _ _ r => if r = 2 then 1 else 0))
        (fun c => by obtain ⟨h5, -⟩ := hr3 c; rw [mk_enz]; simp only [mk, lowF, zE]; split_ifs <;> first | (exfalso; omega) | norm_num)
        (fun c => by obtain ⟨h5, -⟩ := hr3 c; rw [mk_enz]; simp only [mk, highF, zE]; split_ifs <;> first | (exfalso; omega) | norm_num)
      rw [sum_mk 0] at h
      simpa [atF_mul, atC_mul] using h)
  intro s
  cases s with
  | K => exact k1
  | P => exact k2
  | F p =>
    obtain ⟨⟨t, k⟩, hp⟩ := p
    obtain ⟨a, b⟩ := mem_fset.1 hp
    rw [← atF_eq 0 z]; exact k3 t (by omega) k b
  | C c =>
    obtain ⟨⟨t, i, r⟩, hc⟩ := c
    obtain ⟨a, b, c', d⟩ := mem_cset.1 hc
    rw [← atC_eq 0 z]; exact k4 t (by omega) i b r c' d

/-- **Theorem S151 for the cascade network** -/
theorem S151 : S151Statement cascade := fun T n hT hn k x hss hload => S151_net T n hT hn k x hss hload

end EL.Cascade
