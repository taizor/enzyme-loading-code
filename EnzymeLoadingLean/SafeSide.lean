/-
  **The safe side of Theorem 25** (`safe25`): K and P act on every tier of a path of l + 2 tiers.

    1. The test (GenPath.lean): every law satisfies one of the rules (M), (E), (S), and some tier has both signs.
    2. The enzymes explained by (S) take values in [-α, β], and some tier reaches -ω β, some tier ω α (ω = W + 1).
    3. Envelope.lean, ShortCore.lean: the widths of the tiers and the forms of Theorem 25 leave only α = β = 0, hence z = 0.
-/
import EnzymeLoadingLean.PathTest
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

namespace EL.Gen
open Finset EL.Env

/-- 0 = K, 1 = P, both on every tier -/
def extKP : ℕ → Finset (Fin 2) := fun _ => {0, 1}

/-- **a tangent vector that passes the test is zero** -/
theorem zero25 (l : ℕ) (hl : 1 ≤ l) (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ) (hF : Forms (fun u => (N u : ℝ)) l (W + 1))
    (v : Fin 2 → ℝ) (lo hi a : ℕ → ℝ) (H : PTest (l + 2) N extKP W v lo hi a) : (∀ e, v e = 0) ∧ ∀ t < l + 2, lo t = 0 ∧ hi t = 0 := by
  have hmix : ∃ i ≤ l + 1, lo i ≤ 0 ∧ 0 ≤ hi i := by obtain ⟨t, ht, h⟩ := H.mixed (by omega); exact ⟨t, by omega, h⟩
  -- the rule (S)
  let Sp : ℝ → Prop := fun z => ∃ t ≤ l + 1, (0 ≤ z ∧ lo t ≤ -((W + 1) * z)) ∨ (z ≤ 0 ∧ -((W + 1) * z) ≤ hi t)
  let Er : ℕ → ℝ → Prop := fun t z => (hi t < 0 ∧ 0 < z ∧ -hi t ≤ z) ∨ (0 < lo t ∧ z < 0 ∧ lo t ≤ -z)
  obtain ⟨sE, sT⟩ := H.2 (fun e => Sp (v e)) (fun t => (lo t ≤ 0 ∧ 0 ≤ hi t) ∨ (∃ e, Er t (v e)) ∨ (1 ≤ t ∧ Er t (a (t - 1))) ∨ (t < l + 1 ∧ Sp (a t)))
    ⟨fun t _ h1 h2 => Or.inl ⟨h1, h2⟩, fun t _ e _ _ h => Or.inr (Or.inl ⟨e, h⟩), fun t ht e _ _ h => ⟨t, by omega, h⟩,
     fun t _ _ h => Or.inr (Or.inr (Or.inl ⟨by omega, h⟩)), fun t ht _ h => Or.inr (Or.inr (Or.inr ⟨by omega, t + 1, by omega, h⟩))⟩
  let zK := v 0
  let zP := v 1
  have sK : Sp zK := sE 0
  have sP : Sp zP := sE 1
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
    refine ⟨fun t ht => ?_, fun t ht => H.1.mem t (by omega), fun t ht α' β' h1 h2 h3 h4 => ?_⟩
    · have hve : ∀ e, -α ≤ v e ∧ v e ≤ β := fun e => by fin_cases e; exacts [bK, bP]
      rcases sT t (by omega) with h | ⟨e, h⟩ | ⟨h1, h⟩ | ⟨h, h'⟩
      · exact Or.inl h
      · rcases h with ⟨p, q, s⟩ | ⟨p, q, s⟩
        · right; left; exact ⟨p, Or.inl (by linarith [(hve e).2])⟩
        · right; right; exact ⟨p, Or.inl (by linarith [(hve e).1])⟩
      · rcases h with ⟨p, q, s⟩ | ⟨p, q, s⟩
        · right; left; exact ⟨p, Or.inr (Or.inl ⟨h1, q, s⟩)⟩
        · right; right; exact ⟨p, Or.inr (Or.inl ⟨h1, q, s⟩)⟩
      · obtain ⟨b1, b2⟩ := ba t h h'
        by_cases p1 : hi t < 0
        · right; left; exact ⟨p1, Or.inr (Or.inr ⟨h, b1⟩)⟩
        · by_cases p2 : 0 < lo t
          · right; right; exact ⟨p2, Or.inr (Or.inr ⟨h, b2⟩)⟩
          · left; exact ⟨not_lt.1 p2, not_lt.1 p1⟩
    · have := H.1.width t (by omega) (-α') β' (by linarith) (fun e _ => by
        fin_cases e
        · exact ⟨by have := bK.1; change -α' ≤ zK; linarith, by have := bK.2; change zK ≤ β'; linarith⟩
        · exact ⟨by have := bP.1; change -α' ≤ zP; linarith, by have := bP.2; change zP ≤ β'; linarith⟩) h4
      rw [sub_neg_eq_add, add_comm] at this; exact this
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
  exact ⟨fun e => by fin_cases e; exacts [zK0, zP0], fun t ht => hall t (by omega)⟩

/-- the network: K and P on every tier of a path of T tiers -/
def netKP (T : ℕ) (hT : 0 < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) := path T n extKP hn ⟨0, by simp [extKP]⟩ (fun e => ⟨0, hT, by fin_cases e <;> simp [extKP]⟩)

/-- **the safe side of Theorem 25** -/
theorem safe25 (l : ℕ) (hl : 1 ≤ l) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) :
    0 < EL.Path.WstarT (fun u => (n u : ℝ)) (l + 2) ∧ (netKP (l + 2) (by omega) n hn).Safe (1 / EL.Path.WstarT (fun u => (n u : ℝ)) (l + 2)) := by
  have hN : ∀ u, (1 : ℝ) ≤ n u := fun u => by exact_mod_cast hn u
  have hW : 0 < EL.Path.WstarT (fun u => (n u : ℝ)) (l + 2) := by have := WstarT_ge (fun u => (n u : ℝ)) l hN hl; have := hN 0; linarith
  exact ⟨hW, path_safe _ hW (fun v lo hi a hd hc => zero25 l hl n hn _ (forms_of_ge _ l hN hl _ le_rfl) v lo hi a ⟨hd, hc⟩)⟩
end EL.Gen
