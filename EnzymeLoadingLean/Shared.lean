/-
  **Paths with one shared enzyme K** (`shared` in Statement.lean): what Theorems 18 to 23 have in common.

  Safe side: `NT`, the test with the numbers of the tiers; tiers without K can be removed (`NT.drop_last`, `NT.drop_first`); if K = 0, everything is 0
  (`NT.zero`); so only K = 1 is left (`shared_safe`).
  Unsafe side: `Reach`, the sizes of the top forms that can be reached from tier to tier; a value above W + 1 on a last tier with K, or a tier
  with more than W + 1 sites, extends to all tiers (`Cfg.up'`, `Cfg.down'`) and forces all laws (`unsafe_shared`).
-/
import EnzymeLoadingLean.TwoThresholds

set_option Elab.async false

namespace EL.Gen
open Finset

/-! ### the test; removing tiers -/

/-- the closed sets of laws; the shared kinase K acts on the tiers in S; Kz: K may be taken for granted -/
structure NC (T : ℕ) (ω : ℝ) (S : ℕ → Prop) (Kz : Prop) (k : ℝ) (lo hi a : ℕ → ℝ) (cK : Prop) (cT : ℕ → Prop) : Prop where
  kz : Kz → cK
  m : ∀ t < T, lo t ≤ 0 → 0 ≤ hi t → cT t
  eK : ∀ t < T, S t → cK → Er (lo t) (hi t) k → cT t
  sK : ∀ t < T, S t → cT t → Sr ω (lo t) (hi t) k → cK
  eU : ∀ t, t + 1 < T → cT t → Er (lo (t + 1)) (hi (t + 1)) (a t) → cT (t + 1)
  sU : ∀ t, t + 1 < T → cT (t + 1) → Sr ω (lo (t + 1)) (hi (t + 1)) (a t) → cT t

/-- the numbers of the test: k is the value of the shared enzyme K, y the one of the other own enzyme of tier 0, e t the one of the own enzyme of tier t (t in O) -/
structure NT (T : ℕ) (n : ℕ → ℝ) (ω : ℝ) (S O : ℕ → Prop) (Kz : Prop) (k y : ℝ) (e lo hi a : ℕ → ℝ) : Prop where
  mem : ∀ t < T, lo t ≤ a t ∧ a t ≤ hi t
  w0 : ∀ u w : ℝ, u < w → (u ≤ y ∧ y ≤ w) → (O 0 → u ≤ e 0 ∧ e 0 ≤ w) → (S 0 → u ≤ k ∧ k ≤ w) → hi 0 - lo 0 < n 0 * (w - u)
  w : ∀ t, t + 1 < T → ∀ u w : ℝ, u < w → (u ≤ a t ∧ a t ≤ w) → (O (t + 1) → u ≤ e (t + 1) ∧ e (t + 1) ≤ w) → (S (t + 1) → u ≤ k ∧ k ≤ w) → hi (t + 1) - lo (t + 1) < n (t + 1) * (w - u)
  he : ∀ t < T, O t → Sr ω (lo t) (hi t) (e t)
  hy : Sr ω (lo 0) (hi 0) y
  cl : ∀ cK cT, NC T ω S Kz k lo hi a cK cT → cK ∧ ∀ t < T, cT t

/-- a tier with both signs that explains all its enzymes is 0 -/
theorem own_zero (N ω l h y e : ℝ) (hN : 1 ≤ N) (hω : N ≤ ω) (hl : l ≤ 0) (hh : 0 ≤ h) (hy : Sr ω l h y) (he : Sr ω l h e)
    (w : ∀ u w : ℝ, u < w → (u ≤ y ∧ y ≤ w) → (u ≤ e ∧ e ≤ w) → (u ≤ 0 ∧ 0 ≤ w) → h - l < N * (w - u)) : l = 0 ∧ h = 0 ∧ y = 0 ∧ e = 0 := by
  have ω0 : 0 < ω := by linarith
  have mem : ∀ x, Sr ω l h x → -h / ω ≤ x ∧ x ≤ -l / ω := fun x hx => by
    rw [div_le_iff₀ ω0, le_div_iff₀ ω0]
    rcases hx with ⟨a, b⟩ | ⟨a, b⟩
    · have := mul_nonneg ω0.le a; constructor <;> linarith
    · have := mul_nonneg ω0.le (neg_nonneg.2 a); constructor <;> linarith
  have hd : h - l ≤ 0 := by
    by_contra hc; push Not at hc
    have h1 := w (-h / ω) (-l / ω) (by rw [div_lt_div_iff_of_pos_right ω0]; linarith) (mem y hy) (mem e he)
      ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) ω0.le, div_nonneg (by linarith) ω0.le⟩
    have h2 : N * (-l / ω - -h / ω) ≤ ω * (-l / ω - -h / ω) := mul_le_mul_of_nonneg_right hω (by rw [← sub_div]; exact div_nonneg (by linarith) ω0.le)
    rw [← sub_div, mul_div_cancel₀ _ ω0.ne'] at h2; rw [← sub_div] at h1; linarith
  obtain rfl : l = 0 := by linarith
  obtain rfl : h = 0 := by linarith
  have z : ∀ x, Sr ω 0 0 x → x = 0 := fun x hx => by have := mem x hx; simp at this; linarith
  exact ⟨rfl, rfl, z y hy, z e he⟩

theorem own_zero' (N ω l h y e : ℝ) (o : Prop) (hN : 1 ≤ N) (hω : N ≤ ω) (hl : l ≤ 0) (hh : 0 ≤ h) (hy : Sr ω l h y) (he : o → Sr ω l h e)
    (w : ∀ u w : ℝ, u < w → (u ≤ y ∧ y ≤ w) → (o → u ≤ e ∧ e ≤ w) → (u ≤ 0 ∧ 0 ≤ w) → h - l < N * (w - u)) : l = 0 ∧ h = 0 ∧ y = 0 ∧ (o → e = 0) := by
  by_cases ho : o
  · have r := own_zero N ω l h y e hN hω hl hh hy (he ho) (fun u w' a b c d => w u w' a b (fun _ => c) d)
    exact ⟨r.1, r.2.1, r.2.2.1, fun _ => r.2.2.2⟩
  · have r := own_zero N ω l h y y hN hω hl hh hy hy (fun u w' a b _ d => w u w' a b (fun h => absurd h ho) d)
    exact ⟨r.1, r.2.1, r.2.2.1, fun h => absurd h ho⟩

theorem Sr_zero {ω l h : ℝ} (hlh : l ≤ h) : Sr ω l h 0 := by
  rcases le_total l 0 with hl | hl
  · exact Or.inl ⟨le_rfl, by linarith⟩
  · exact Or.inr ⟨le_rfl, by linarith⟩
theorem not_Er_zero {l h : ℝ} : ¬ Er l h 0 := by rintro (h | h) <;> linarith [h.2.1]

section
variable {T : ℕ} {n : ℕ → ℝ} {ω : ℝ} {S O : ℕ → Prop} {Kz : Prop} {k y : ℝ} {e lo hi a : ℕ → ℝ}

/-- **the last tier can be removed** (if K does not act on it or is 0) -/
theorem NT.drop_last (H : NT (T + 2) n ω S O Kz k y e lo hi a) (hN : 1 ≤ n (T + 1)) (hω : n (T + 1) ≤ ω) (hS : S (T + 1) → Kz ∧ k = 0) : NT (T + 1) n ω S O Kz k y e lo hi a := by
  refine ⟨fun t ht => H.mem t (by omega), H.w0, fun t ht => H.w t (by omega), fun t ht => H.he t (by omega), H.hy, fun cK cT C => ?_⟩
  have key : lo (T + 1) ≤ 0 → 0 ≤ hi (T + 1) → Sr ω (lo (T + 1)) (hi (T + 1)) (a T) → a T = 0 := fun h1 h2 h3 =>
    (own_zero' _ ω _ _ _ _ _ hN hω h1 h2 h3 (H.he (T + 1) (by omega)) (fun u w huw a1 a2 a3 => H.w T (by omega) u w huw a1 a2 (fun hs => by rw [(hS hs).2]; exact a3))).2.2.1
  have r := H.cl cK (fun t => (t ≤ T ∧ cT t) ∨ (t = T + 1 ∧ (cT T ∨ (lo t ≤ 0 ∧ 0 ≤ hi t)))) ⟨C.kz, fun t ht h1 h2 => ?_, fun t ht hs hK h => ?_, fun t ht hs hT h => ?_, fun t ht hT h => ?_, fun t ht hT h => ?_⟩
  · refine ⟨r.1, fun t ht => ?_⟩
    rcases r.2 t (by omega) with h | h
    · exact h.2
    · omega
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with h' | rfl
    · exact Or.inl ⟨by omega, C.m t (by omega) h1 h2⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨h1, h2⟩⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with h' | rfl
    · exact Or.inl ⟨by omega, C.eK t (by omega) hs hK h⟩
    · rw [(hS hs).2] at h; exact absurd h not_Er_zero
  · rcases hT with ⟨h', hT⟩ | ⟨rfl, _⟩
    · exact C.sK t (by omega) hs hT h
    · exact C.kz (hS hs).1
  · rcases hT with ⟨h', hT⟩ | ⟨rfl, _⟩
    · rcases Nat.lt_or_eq_of_le h' with h'' | rfl
      · exact Or.inl ⟨by omega, C.eU t (by omega) hT h⟩
      · exact Or.inr ⟨rfl, Or.inl hT⟩
    · omega
  · rcases hT with ⟨h', hT⟩ | ⟨h', hT⟩
    · exact Or.inl ⟨by omega, C.sU t (by omega) hT h⟩
    · obtain rfl : t = T := by omega
      rcases hT with hT | ⟨h1, h2⟩
      · exact Or.inl ⟨le_rfl, hT⟩
      · have m := H.mem t (by omega); rw [key h1 h2 h] at m
        exact Or.inl ⟨le_rfl, C.m t (by omega) m.1 m.2⟩

/-- **the first tier can be removed** (if K does not act on it); its top form becomes the kinase of the next tier -/
theorem NT.drop_first (H : NT (T + 2) n ω S O Kz k y e lo hi a) (hN : 1 ≤ n 0) (hω : n 0 ≤ ω) (hS : ¬ S 0) :
    NT (T + 1) (fun t => n (t + 1)) ω (fun t => S (t + 1)) (fun t => O (t + 1)) Kz k (a 0) (fun t => e (t + 1)) (fun t => lo (t + 1)) (fun t => hi (t + 1)) (fun t => a (t + 1)) := by
  have key : lo 0 ≤ 0 → 0 ≤ hi 0 → a 0 = 0 := fun h1 h2 => by
    have h := own_zero' _ ω _ _ _ _ _ hN hω h1 h2 H.hy (H.he 0 (by omega)) (fun u w huw a1 a2 _ => H.w0 u w huw a1 a2 (fun hs => absurd hs hS))
    have m := H.mem 0 (by omega); rw [h.1, h.2.1] at m; exact le_antisymm m.2 m.1
  have s1 : Sr ω (lo 1) (hi 1) 0 := Sr_zero (by have := H.mem 1 (by omega); linarith)
  refine ⟨fun t ht => H.mem (t + 1) (by omega), H.w 0 (by omega), fun t ht => H.w (t + 1) (by omega), fun t ht => H.he (t + 1) (by omega), ?_, fun cK cT C => ?_⟩
  · refine (H.cl True (fun t => t = 0 → Sr ω (lo 1) (hi 1) (a 0)) ⟨fun _ => trivial, fun t ht h1 h2 h => ?_, fun t ht hs _ _ h => ?_, fun _ _ _ _ _ => trivial, fun t ht _ _ h => by omega, fun t ht _ h h' => ?_⟩).2 0 (by omega) rfl
    · subst h; rw [key h1 h2]; exact s1
    · subst h; exact absurd hs hS
    · subst h'; exact h
  · have r := H.cl cK (fun t => (t = 0 ∧ ((lo 0 ≤ 0 ∧ 0 ≤ hi 0) ∨ cT 0)) ∨ (∃ s, t = s + 1 ∧ cT s)) ⟨C.kz, fun t ht h1 h2 => ?_, fun t ht hs hK h => ?_, fun t ht hs hT h => ?_, fun t ht hT h => ?_, fun t ht hT h => ?_⟩
    · refine ⟨r.1, fun t ht => ?_⟩
      rcases r.2 (t + 1) (by omega) with h | ⟨s, h, h'⟩
      · omega
      · obtain rfl : t = s := by omega
        exact h'
    · rcases t with _ | s
      · exact Or.inl ⟨rfl, Or.inl ⟨h1, h2⟩⟩
      · exact Or.inr ⟨s, rfl, C.m s (by omega) h1 h2⟩
    · rcases t with _ | s
      · exact absurd hs hS
      · exact Or.inr ⟨s, rfl, C.eK s (by omega) hs hK h⟩
    · rcases hT with ⟨rfl, _⟩ | ⟨s, rfl, hT⟩
      · exact absurd hs hS
      · exact C.sK s (by omega) hs hT h
    · rcases hT with ⟨rfl, hT | hT⟩ | ⟨s, rfl, hT⟩
      · rw [key hT.1 hT.2] at h; exact absurd h not_Er_zero
      · exact Or.inr ⟨0, rfl, hT⟩
      · exact Or.inr ⟨s + 1, rfl, C.eU s (by omega) hT h⟩
    · rcases hT with ⟨h', _⟩ | ⟨s, h', hT⟩
      · omega
      · obtain rfl : t = s := by omega
        rcases t with _ | s
        · exact Or.inl ⟨rfl, Or.inr hT⟩
        · exact Or.inr ⟨s, rfl, C.sU s (by omega) hT h⟩

/-- **K = 0: everything is 0**, by removing the tiers -/
theorem NT.zero (hn : ∀ t, 1 ≤ n t) (T : ℕ) (hω : ∀ t < T + 1, n t ≤ ω) (hK : Kz) (hk : k = 0) (H : NT (T + 1) n ω S O Kz k y e lo hi a) :
    y = 0 ∧ ∀ t < T + 1, lo t = 0 ∧ hi t = 0 ∧ (O t → e t = 0) := by
  subst hk
  induction T with
  | zero =>
    have c := (H.cl True (fun t => lo t ≤ 0 ∧ 0 ≤ hi t) ⟨fun _ => trivial, fun t _ h1 h2 => ⟨h1, h2⟩, fun t _ _ _ h => absurd h not_Er_zero, fun _ _ _ _ _ => trivial, fun t ht => by omega, fun t ht => by omega⟩).2 0 one_pos
    have h := own_zero' _ ω _ _ _ _ _ (hn 0) (hω 0 one_pos) c.1 c.2 H.hy (H.he 0 one_pos) (fun u w huw a1 a2 a3 => H.w0 u w huw a1 a2 (fun _ => a3))
    refine ⟨h.2.2.1, fun t ht => ?_⟩
    obtain rfl : t = 0 := by omega
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  | succ T ih =>
    obtain ⟨h1, h2⟩ := ih (fun t ht => hω t (by omega)) (H.drop_last (hn _) (hω _ (by omega)) (fun _ => ⟨hK, rfl⟩))
    have aT : a T = 0 := by have m := H.mem T (by omega); obtain ⟨p, q, _⟩ := h2 T (by omega); rw [p, q] at m; exact le_antisymm m.2 m.1
    have c := (H.cl True (fun t => t = T + 1 → lo t ≤ 0 ∧ 0 ≤ hi t) ⟨fun _ => trivial, fun t _ h1 h2 _ => ⟨h1, h2⟩, fun t _ _ _ h => absurd h not_Er_zero, fun _ _ _ _ _ => trivial, fun t ht _ h h' => by
      obtain rfl : t = T := by omega
      rw [aT] at h; exact absurd h not_Er_zero, fun t ht _ _ h => by omega⟩).2 (T + 1) (by omega) rfl
    have h := own_zero' _ ω _ _ _ _ _ (hn _) (hω _ (by omega)) c.1 c.2 (Sr_zero (by linarith [c.1, c.2])) (H.he _ (by omega)) (fun u w huw a1 a2 a3 => H.w T (by omega) u w huw (by rw [aT]; exact a1) a2 (fun _ => a3))
    refine ⟨h1, fun t ht => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with h' | rfl
    · exact h2 t h'
    · exact ⟨h.1, h.2.1, h.2.2.2⟩
end

/-- removing the last tiers -/
theorem drop_lasts {n : ℕ → ℝ} {ω : ℝ} {S O : ℕ → Prop} {k y : ℝ} {e lo hi c : ℕ → ℝ} (hn : ∀ t, 1 ≤ n t) (b : ℕ) (d : ℕ) (hω : ∀ t, b < t → t ≤ b + d → n t ≤ ω) (hS : ∀ t, b < t → ¬ S t)
    (H : NT (b + 1 + d) n ω S O False k y e lo hi c) : NT (b + 1) n ω S O False k y e lo hi c := by
  induction d with
  | zero => exact H
  | succ d ih =>
    refine ih (fun t h1 h2 => hω t h1 (by omega)) ?_
    have := NT.drop_last (T := b + d) (by rw [show b + d + 2 = b + 1 + (d + 1) by omega]; exact H) (hn _) (hω _ (by omega) (by omega)) (fun h => absurd h (hS _ (by omega)))
    rwa [show b + 1 + d = b + d + 1 by omega]

/-- removing the first tiers -/
theorem drop_firsts {ω : ℝ} {k : ℝ} (L a : ℕ) : ∀ {n : ℕ → ℝ} {S O : ℕ → Prop} {y : ℝ} {e lo hi c : ℕ → ℝ}, (∀ t, 1 ≤ n t) → (∀ t < a, n t ≤ ω) → (∀ t < a, ¬ S t) →
    NT (a + L + 1) n ω S O False k y e lo hi c → ∃ y', NT (L + 1) (fun t => n (a + t)) ω (fun t => S (a + t)) (fun t => O (a + t)) False k y' (fun t => e (a + t)) (fun t => lo (a + t)) (fun t => hi (a + t)) (fun t => c (a + t)) := by
  induction a with
  | zero => intro n S O y e lo hi c _ _ _ H; simp only [Nat.zero_add] at H ⊢; exact ⟨y, H⟩
  | succ a ih =>
    intro n S O y e lo hi c hn hω hS H
    have h := NT.drop_first (T := a + L) (by rw [show a + L + 2 = a + 1 + L + 1 by omega]; exact H) (hn 0) (hω 0 (by omega)) (hS 0 (by omega))
    obtain ⟨y', h'⟩ := ih (n := fun t => n (t + 1)) (fun t => hn _) (fun t ht => hω _ (by omega)) (fun t ht => hS _ (by omega)) h
    refine ⟨y', ?_⟩
    simpa only [show ∀ t, a + t + 1 = a + 1 + t from fun t => by omega] using h'

/-! ### the network -/

section
variable (n : ℕ → ℕ) (T : ℕ) (S O : ℕ → Prop) (E : Prop) (W : ℝ)

theorem mem_shared (t : ℕ) : ((.inl () : Enz T O E) ∈ extS T S O E t ↔ S t) ∧ (∀ s, (.inr (.inl s) : Enz T O E) ∈ extS T S O E t ↔ s.1.1 = t) ∧
    ∀ x, (.inr (.inr x) : Enz T O E) ∈ extS T S O E t ↔ t = 0 := by simp [extS]

open Classical in
/-- the own enzyme of tier t, and the other one of tier 0 -/
noncomputable def ph (v : Enz T O E → ℝ) (t : ℕ) : ℝ := if h : ∃ h : t < T, O t then v (.inr (.inl ⟨⟨t, h.1⟩, h.2⟩)) else 0
open Classical in
noncomputable def k0 (v : Enz T O E → ℝ) : ℝ := if h : E then v (.inr (.inr ⟨(), h⟩)) else ph T O E v 0

/-- the test on the network gives the numbers -/
theorem facts (hT : 0 < T) (h0 : E ∨ O 0) (Kz : Prop) (v : Enz T O E → ℝ) (lo hi c : ℕ → ℝ) (H : PTest T n (extS T S O E) W v lo hi c) :
    NT T (fun t => (n t : ℝ)) (W + 1) S O Kz (v (.inl ())) (k0 T O E v) (ph T O E v) lo hi c := by
  have ev : ∀ t (ht : t < T) (ho : O t), ph T O E v t = v (.inr (.inl ⟨⟨t, ht⟩, ho⟩)) := fun t ht ho => dite_eq_left ⟨ht, ho⟩
  have ek : ∀ x, k0 T O E v = v (.inr (.inr x)) := fun x => dite_eq_left x.2
  have mem := mem_shared T S O E
  have own := H.2 (fun e => match e with
      | .inl _ => True
      | .inr (.inl s) => Sr (W + 1) (lo s.1.1) (hi s.1.1) (v (.inr (.inl s)))
      | .inr (.inr x) => Sr (W + 1) (lo 0) (hi 0) (v (.inr (.inr x)))) (fun _ => True)
    ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun t ht e he _ h => by
      rcases e with e | s | x
      · trivial
      · obtain rfl := ((mem t).2.1 s).1 he; exact h
      · obtain rfl := ((mem t).2.2 x).1 he; exact h, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  have he : ∀ t < T, O t → Sr (W + 1) (lo t) (hi t) (ph T O E v t) := fun t ht ho => by rw [ev t ht ho]; exact own.1 (.inr (.inl ⟨⟨t, ht⟩, ho⟩))
  have hull : ∀ t (u w : ℝ), (t = 0 → u ≤ k0 T O E v ∧ k0 T O E v ≤ w) → (O t → u ≤ ph T O E v t ∧ ph T O E v t ≤ w) → (S t → u ≤ v (.inl ()) ∧ v (.inl ()) ≤ w) →
      ∀ e ∈ extS T S O E t, u ≤ v e ∧ v e ≤ w := fun t u w h1 h2 h3 e he => by
    rcases e with e | s | x
    · exact h3 ((mem t).1.1 he)
    · obtain rfl := ((mem t).2.1 s).1 he; have := h2 s.2; rwa [ev s.1.1 s.1.2 s.2] at this
    · have := h1 (((mem t).2.2 x).1 he); rwa [ek x] at this
  refine ⟨H.1.mem, fun u w huw h1 h2 h3 => H.1.width 0 hT u w huw (hull 0 u w (fun _ => h1) h2 h3) (fun h => absurd h (lt_irrefl _)),
    fun t ht u w huw h1 h2 h3 => H.1.width (t + 1) ht u w huw (hull (t + 1) u w (fun h => by omega) h2 h3) (fun _ => h1), he, ?_, fun cK cT C => ?_⟩
  · by_cases h : E
    · rw [ek ⟨(), h⟩]; exact own.1 (.inr (.inr ⟨(), h⟩))
    · rw [show k0 T O E v = ph T O E v 0 from dite_eq_right h]; exact he 0 hT (h0.resolve_left h)
  · have r := H.2 (fun e => match e with
        | .inl _ => cK
        | .inr (.inl s) => cT s.1.1
        | .inr (.inr _) => cT 0) cT
      ⟨C.m, fun t ht e he h1 h2 => ?_, fun t ht e he h1 h2 => ?_, C.eU, C.sU⟩
    · exact ⟨r.1 (.inl ()), r.2⟩
    · rcases e with e | s | x
      · exact C.eK t ht ((mem t).1.1 he) h1 h2
      · obtain rfl := ((mem t).2.1 s).1 he; exact h1
      · obtain rfl := ((mem t).2.2 x).1 he; exact h1
    · rcases e with e | s | x
      · exact C.sK t ht ((mem t).1.1 he) h1 h2
      · obtain rfl := ((mem t).2.1 s).1 he; exact h1
      · obtain rfl := ((mem t).2.2 x).1 he; exact h1

/-- if K = 0, everything is 0 -/
theorem shared_zero (hn : ∀ t, 1 ≤ n t) (hT : 0 < T) (hE : E ∨ O 0) (hω : ∀ t < T, (n t : ℝ) ≤ W + 1)
    (v : Enz T O E → ℝ) (lo hi c : ℕ → ℝ) (H1 : PTest T n (extS T S O E) W v lo hi c) (v0 : v (.inl ()) = 0) : (∀ e, v e = 0) ∧ ∀ t < T, lo t = 0 ∧ hi t = 0 := by
  have hN : ∀ t, (1 : ℝ) ≤ n t := fun t => by exact_mod_cast hn t
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  obtain ⟨z1, z2⟩ := NT.zero hN T' hω trivial v0 (facts n (T' + 1) S O E W hT hE True v lo hi c H1)
  refine ⟨fun e => ?_, fun t ht => ⟨(z2 t ht).1, (z2 t ht).2.1⟩⟩
  rcases e with e | s | x
  · exact v0
  · have := (z2 s.1.1 s.1.2).2.2 s.2; rwa [show ph (T' + 1) O E v s.1.1 = v (.inr (.inl s)) from dite_eq_left ⟨s.1.2, s.2⟩] at this
  · rwa [show k0 (T' + 1) O E v = v (.inr (.inr x)) from dite_eq_left x.2] at z1

/-- **safe side**: it is enough to exclude the numbers with K = 1 -/
theorem shared_test (hn : ∀ t, 1 ≤ n t) (hT : 0 < T) (hE : E ∨ O 0) (hω : ∀ t < T, (n t : ℝ) ≤ W + 1)
    (H : ∀ y e lo hi c, NT T (fun t => (n t : ℝ)) (W + 1) S O False 1 y e lo hi c → (¬ E → y = e 0) → (∃ t < T, lo t ≤ 0 ∧ 0 ≤ hi t) → False)
    (v : Enz T O E → ℝ) (lo hi c : ℕ → ℝ) (H1 : PTest T n (extS T S O E) W v lo hi c) : (∀ e, v e = 0) ∧ ∀ t < T, lo t = 0 ∧ hi t = 0 := by
  have v0 : v (.inl ()) = 0 := by
    refine normalize n W (fun _ => True) (.inl ()) (fun v lo hi c H1 hv _ => ?_) (fun _ _ _ h => h) v lo hi c H1 trivial
    have F := facts n T S O E W hT hE False v lo hi c H1
    rw [hv] at F
    exact H _ _ _ _ _ F (fun h => dite_eq_right h) (H1.mixed hT)
  exact shared_zero n T S O E W hn hT hE hω v lo hi c H1 v0

theorem shared_safe (hn : ∀ t, 1 ≤ n t) (hT : 0 < T) (hS : ∃ t < T, S t) (h0 : S 0 ∨ O 0) (hE : E ∨ O 0) (hW : 0 < W) (hω : ∀ t < T, (n t : ℝ) ≤ W + 1)
    (H : ∀ y e lo hi c, NT T (fun t => (n t : ℝ)) (W + 1) S O False 1 y e lo hi c → (¬ E → y = e 0) → (∃ t < T, lo t ≤ 0 ∧ 0 ≤ hi t) → False) : (shared T S O E n hn hT hS h0).Safe (1 / W) :=
  path_safe _ hW fun v lo hi c hd hc => shared_test n T S O E W hn hT hE hω H v lo hi c ⟨hd, hc⟩
end

/-- the rules in the form used on the paths where K = 1 acts on all tiers -/
theorem NT.rules {T : ℕ} {n : ℕ → ℝ} {ω : ℝ} {S O : ℕ → Prop} {y : ℝ} {e lo hi a : ℕ → ℝ} (H : NT (T + 1) n ω S O False 1 y e lo hi a) :
    (∀ t ≤ T, (lo t ≤ 0 ∧ 0 ≤ hi t) ∨ (hi t < 0 ∧ -hi t ≤ 1) ∨ (∃ u, t = u + 1 ∧ Er (lo t) (hi t) (a u)) ∨ (t < T ∧ Sr ω (lo (t + 1)) (hi (t + 1)) (a t))) ∧ ∃ t ≤ T, lo t ≤ -ω := by
  have r := (H.cl True (fun t => (lo t ≤ 0 ∧ 0 ≤ hi t) ∨ (hi t < 0 ∧ -hi t ≤ 1) ∨ (∃ u, t = u + 1 ∧ Er (lo t) (hi t) (a u)) ∨ (t < T ∧ Sr ω (lo (t + 1)) (hi (t + 1)) (a t)))
    ⟨fun _ => trivial, fun t _ h1 h2 => Or.inl ⟨h1, h2⟩, fun t _ _ _ h => Or.inr (Or.inl (by rcases h with h | h; exacts [⟨h.1, h.2.2⟩, by linarith [h.2.1]])), fun _ _ _ _ _ => trivial,
     fun t _ _ h => Or.inr (Or.inr (Or.inl ⟨t, rfl, h⟩)), fun t ht _ h => Or.inr (Or.inr (Or.inr ⟨by omega, h⟩))⟩).2
  refine ⟨fun t ht => r t (by omega), (H.cl (∃ t ≤ T, lo t ≤ -ω) (fun _ => True) ⟨False.elim, fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun t ht _ _ h => ⟨t, by omega, ?_⟩, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩).1⟩
  rcases h with h | h; exacts [by linarith [h.2], by linarith [h.1]]

/-! ### the unsafe side: a configuration on some tiers extends to all tiers -/

/-- the strict rules on the tiers p .. q -/
structure NS (S : ℕ → Prop) (ω k : ℝ) (dK dU : ℕ → Prop) (l h : ℕ → ℝ) (p q : ℕ) (cK : Prop) (cT : ℕ → Prop) : Prop where
  m : ∀ t, p ≤ t → t ≤ q → l t * h t < 0 → cT t
  eK : ∀ t, p ≤ t → t ≤ q → S t → dK t → cK → ((l t + k) * h t < 0 ∨ (h t + k) * l t < 0) → cT t
  sK : ∀ t, p ≤ t → t ≤ q → S t → ¬ dK t → cT t → ((l t + ω * k) * k < 0 ∨ (h t + ω * k) * k < 0) → cK
  eU : ∀ t, p ≤ t → t + 1 ≤ q → dU (t + 1) → cT t → ((l (t + 1) + h t) * h (t + 1) < 0 ∨ (h (t + 1) + h t) * l (t + 1) < 0) → cT (t + 1)
  sU : ∀ t, p ≤ t → t + 1 ≤ q → ¬ dU (t + 1) → cT (t + 1) → ((l (t + 1) + ω * h t) * h t < 0 ∨ (h (t + 1) + ω * h t) * h t < 0) → cT t

/-- values on the tiers p .. q for which every law of these tiers is forced; y drives tier p; without E there is no such enzyme on tier 0 -/
structure Cfg (n : ℕ → ℕ) (S O : ℕ → Prop) (E : Prop) (ω : ℝ) (p q : ℕ) (k y : ℝ) (dK dU : ℕ → Prop) (l h e : ℕ → ℝ) : Prop where
  w : ∀ t, p ≤ t → t ≤ q → ∀ u w : ℝ, u < w → (u ≤ (if t = p then y else h (t - 1)) ∧ (if t = p then y else h (t - 1)) ≤ w) → (O t → u ≤ e t ∧ e t ≤ w) → (S t → u ≤ k ∧ k ≤ w) → |h t - l t| < n t * (w - u)
  se : ∀ t, p ≤ t → t ≤ q → O t → (l t + ω * e t) * e t < 0 ∨ (h t + ω * e t) * e t < 0
  sy : (l p + ω * y) * y < 0 ∨ (h p + ω * y) * y < 0
  hq : h q ≠ 0
  ye : ¬ E → p = 0 → y = e p
  x : ∀ cK cT, NS S ω k dK dU l h p q cK cT → (∀ t, p ≤ t → t ≤ q → cT t) ∧ ((∃ t, p ≤ t ∧ t ≤ q ∧ S t) → cK)

section
variable {n : ℕ → ℕ} {S O : ℕ → Prop} {E : Prop} {ω : ℝ} {p q : ℕ} {k y : ℝ} {dK dU : ℕ → Prop} {l h e : ℕ → ℝ}

/-- K is free as long as it acts on none of the tiers -/
theorem Cfg.free (C : Cfg n S O E ω p q k y dK dU l h e) (hs : ¬ ∃ t, p ≤ t ∧ t ≤ q ∧ S t) (k' : ℝ) (dK' : ℕ → Prop) : Cfg n S O E ω p q k' y dK' dU l h e :=
  ⟨fun t h1 h2 u w huw a1 a2 _ => C.w t h1 h2 u w huw a1 a2 (fun h => absurd ⟨t, h1, h2, h⟩ hs), C.se, C.sy, C.hq, C.ye,
   fun cK cT N => C.x cK cT ⟨N.m, fun t h1 h2 h => absurd ⟨t, h1, h2, h⟩ hs, fun t h1 h2 h => absurd ⟨t, h1, h2, h⟩ hs, N.eU, N.sU⟩⟩

theorem half_sr (hω : 0 < ω) (z : ℝ) (hz : z ≠ 0) : (z + ω * (-z / (2 * ω))) * (-z / (2 * ω)) < 0 := by
  have h1 : ω * (-z / (2 * ω)) = -z / 2 := by field_simp
  have h2 : (z + -z / 2) * (-z / (2 * ω)) = -(z ^ 2 / (4 * ω)) := by field_simp; ring
  rw [h1, h2]; have := sq_pos_of_ne_zero hz; have : 0 < z ^ 2 / (4 * ω) := by positivity
  linarith

/-- one more tier before p: it is constant -/
theorem Cfg.up' (hn : ∀ t, 1 ≤ n t) (hω : 0 < ω) (C : Cfg n S O E ω (p + 1) q k y dK dU l h e) (hpq : p + 1 ≤ q)
    (hs : (∃ t, p + 1 ≤ t ∧ t ≤ q ∧ S t) ∨ (k = -y / (2 * ω) ∧ ¬ dK p)) :
    Cfg n S O E ω p q k (-y / (2 * ω)) dK (fun t => t ≠ p + 1 ∧ dU t) (Function.update l p y) (Function.update h p y) (Function.update e p (-y / (2 * ω))) := by
  have g : ∀ (f : ℕ → ℝ) (z : ℝ) u, p + 1 ≤ u → Function.update f p z u = f u := fun f z u hu => Function.update_of_ne (by omega) _ _
  have g' : ∀ (f : ℕ → ℝ) (z : ℝ), Function.update f p z p = z := fun f z => Function.update_self _ _ _
  have y0 : y ≠ 0 := by rintro rfl; rcases C.sy with h | h <;> simp at h
  have hv := half_sr hω y y0
  refine ⟨fun t h1 h2 u w huw a1 a2 a3 => ?_, fun t h1 h2 ho => ?_, Or.inl (by rw [g']; exact hv), by rw [g _ _ q hpq]; exact C.hq, fun _ _ => (g' _ _).symm, fun cK cT N => ?_⟩
  · rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
    · rw [g _ _ t h3, g _ _ t h3]; rw [g _ _ t h3] at a2
      refine C.w t h3 h2 u w huw ?_ a2 a3
      rw [ite_eq_right (by omega)] at a1
      by_cases h4 : t = p + 1
      · subst h4; rw [show p + 1 - 1 = p by omega, g'] at a1; simpa using a1
      · rw [ite_eq_right h4]; rwa [g _ _ (t - 1) (by omega)] at a1
    · rw [g', g', sub_self, abs_zero]; have : (1 : ℝ) ≤ n p := by exact_mod_cast hn p
      exact mul_pos (by linarith) (by linarith)
  · rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
    · rw [g _ _ t h3, g _ _ t h3, g _ _ t h3]; exact C.se t h3 h2 ho
    · rw [g', g']; exact Or.inl hv
  · have r := C.x cK cT ⟨fun t h1 h2 h => N.m t (by omega) h2 (by rwa [g _ _ t h1, g _ _ t h1]), fun t h1 h2 hS hd hc h => N.eK t (by omega) h2 hS hd hc (by rwa [g _ _ t h1, g _ _ t h1]),
      fun t h1 h2 hS hd hc h => N.sK t (by omega) h2 hS hd hc (by rwa [g _ _ t h1, g _ _ t h1]),
      fun t h1 h2 hd hc h => N.eU t (by omega) h2 ⟨by omega, hd⟩ hc (by rwa [g _ _ t h1, g _ _ (t + 1) (by omega), g _ _ (t + 1) (by omega)]),
      fun t h1 h2 hd hc h => N.sU t (by omega) h2 (fun hh => hd hh.2) hc (by rwa [g _ _ t h1, g _ _ (t + 1) (by omega), g _ _ (t + 1) (by omega)])⟩
    have cp : cT p := N.sU p le_rfl hpq (fun hh => hh.1 rfl) (r.1 (p + 1) le_rfl hpq) (by rw [g', g _ _ (p + 1) le_rfl, g _ _ (p + 1) le_rfl]; exact C.sy)
    refine ⟨fun t h1 h2 => ?_, fun ⟨t, h1, h2, h3⟩ => ?_⟩
    · rcases Nat.lt_or_eq_of_le h1 with h3 | rfl; exacts [r.1 t h3 h2, cp]
    · rcases hs with hs | ⟨hk, hd⟩
      · exact r.2 hs
      · rcases Nat.lt_or_eq_of_le h1 with h4 | rfl
        · exact r.2 ⟨t, h4, h2, h3⟩
        · exact N.sK p le_rfl h2 h3 hd cp (Or.inl (by rw [g', hk]; exact hv))

/-- one more tier after q: it is constant -/
theorem Cfg.down' (hn : ∀ t, 1 ≤ n t) (hω : 0 < ω) (C : Cfg n S O E ω p q k y dK dU l h e) (hpq : p ≤ q)
    (hs : (∃ t, p ≤ t ∧ t ≤ q ∧ S t) ∨ (k = -(-h q / 2) / (2 * ω) ∧ ¬ dK (q + 1))) :
    Cfg n S O E ω p (q + 1) k y dK (fun t => t = q + 1 ∨ dU t) (Function.update l (q + 1) (-h q / 2)) (Function.update h (q + 1) (-h q / 2)) (Function.update e (q + 1) (-(-h q / 2) / (2 * ω))) := by
  have g : ∀ (f : ℕ → ℝ) (z : ℝ) u, u ≤ q → Function.update f (q + 1) z u = f u := fun f z u hu => Function.update_of_ne (by omega) _ _
  have g' : ∀ (f : ℕ → ℝ) (z : ℝ), Function.update f (q + 1) z (q + 1) = z := fun f z => Function.update_self _ _ _
  have z0 : -h q / 2 ≠ 0 := by have := C.hq; intro hh; apply this; linarith
  have hv := half_sr hω _ z0
  refine ⟨fun t h1 h2 u w huw a1 a2 a3 => ?_, fun t h1 h2 ho => ?_, by rw [g _ _ p hpq, g _ _ p hpq]; exact C.sy, by rw [g']; exact z0, fun h1 h2 => by rw [g _ _ p hpq]; exact C.ye h1 h2, fun cK cT N => ?_⟩
  · rcases Nat.lt_or_eq_of_le h2 with h3 | rfl
    · have h3 : t ≤ q := by omega
      rw [g _ _ t h3, g _ _ t h3]; rw [g _ _ t h3] at a2; rw [g _ _ (t - 1) (by omega)] at a1
      exact C.w t h1 h3 u w huw a1 a2 a3
    · rw [g', g', sub_self, abs_zero]; have : (1 : ℝ) ≤ n (q + 1) := by exact_mod_cast hn _
      exact mul_pos (by linarith) (by linarith)
  · rcases Nat.lt_or_eq_of_le h2 with h3 | rfl
    · have h3 : t ≤ q := by omega
      rw [g _ _ t h3, g _ _ t h3, g _ _ t h3]; exact C.se t h1 h3 ho
    · rw [g', g']; exact Or.inl hv
  · have r := C.x cK cT ⟨fun t h1 h2 h => N.m t h1 (by omega) (by rwa [g _ _ t h2, g _ _ t h2]), fun t h1 h2 hS hd hc h => N.eK t h1 (by omega) hS hd hc (by rwa [g _ _ t h2, g _ _ t h2]),
      fun t h1 h2 hS hd hc h => N.sK t h1 (by omega) hS hd hc (by rwa [g _ _ t h2, g _ _ t h2]),
      fun t h1 h2 hd hc h => N.eU t h1 (by omega) (Or.inr hd) hc (by rwa [g _ _ t (by omega), g _ _ (t + 1) h2, g _ _ (t + 1) h2]),
      fun t h1 h2 hd hc h => N.sU t h1 (by omega) (fun hh => hh.elim (by omega) hd) hc (by rwa [g _ _ t (by omega), g _ _ (t + 1) h2, g _ _ (t + 1) h2])⟩
    have cq : cT (q + 1) := N.eU q hpq le_rfl (Or.inl rfl) (r.1 q hpq le_rfl) (Or.inl (by
      rw [g', g', g _ _ q le_rfl]; have := sq_pos_of_ne_zero C.hq; nlinarith))
    refine ⟨fun t h1 h2 => ?_, fun ⟨t, h1, h2, h3⟩ => ?_⟩
    · rcases Nat.lt_or_eq_of_le h2 with h3 | rfl; exacts [r.1 t h1 (by omega), cq]
    · rcases hs with hs | ⟨hk, hd⟩
      · exact r.2 hs
      · rcases Nat.lt_or_eq_of_le h2 with h4 | rfl
        · exact r.2 ⟨t, h1, by omega, h3⟩
        · exact N.sK (q + 1) h1 le_rfl h3 hd cq (Or.inl (by rw [g', hk]; exact hv))
end

/-- there are such values on the tiers p .. q -/
def HasCfg (n : ℕ → ℕ) (S O : ℕ → Prop) (E : Prop) (ω : ℝ) (p q : ℕ) : Prop := ∃ k y dK dU l h e, Cfg n S O E ω p q k y dK dU l h e

theorem HasCfg.up {n : ℕ → ℕ} {S O : ℕ → Prop} {E : Prop} {ω : ℝ} (hn : ∀ t, 1 ≤ n t) (hω : 0 < ω) {q : ℕ} (p : ℕ) (hpq : p ≤ q) (H : HasCfg n S O E ω p q) : HasCfg n S O E ω 0 q := by
  induction p with
  | zero => exact H
  | succ p ih =>
    obtain ⟨k, y, dK, dU, l, h, e, C⟩ := H
    refine ih (by omega) ?_
    by_cases hs : ∃ t, p + 1 ≤ t ∧ t ≤ q ∧ S t
    · exact ⟨_, _, _, _, _, _, _, C.up' hn hω hpq (Or.inl hs)⟩
    · exact ⟨_, _, _, _, _, _, _, (C.free hs _ (fun _ => False)).up' hn hω hpq (Or.inr ⟨rfl, id⟩)⟩

theorem HasCfg.down {n : ℕ → ℕ} {S O : ℕ → Prop} {E : Prop} {ω : ℝ} (hn : ∀ t, 1 ≤ n t) (hω : 0 < ω) {p q : ℕ} (hpq : p ≤ q) (H : HasCfg n S O E ω p q) (d : ℕ) : HasCfg n S O E ω p (q + d) := by
  induction d with
  | zero => exact H
  | succ d ih =>
    obtain ⟨k, y, dK, dU, l, h, e, C⟩ := ih
    show HasCfg n S O E ω p (q + d + 1)
    by_cases hs : ∃ t, p ≤ t ∧ t ≤ q + d ∧ S t
    · exact ⟨_, _, _, _, _, _, _, C.down' hn hω (by omega) (Or.inl hs)⟩
    · exact ⟨_, _, _, _, _, _, _, (C.free hs _ (fun _ => False)).down' hn hω (by omega) (Or.inr ⟨rfl, id⟩)⟩

/-- **unsafe side**: values on some tiers give values on the path -/
theorem shared_lines (T : ℕ) (S O : ℕ → Prop) (E : Prop) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (hT : 0 < T) (hS : ∃ t < T, S t) (hE : E ∨ O 0) (W : ℝ) (hW : 0 < W)
    (p q : ℕ) (hpq : p ≤ q) (hq : q < T) (H : HasCfg n S O E (W + 1) p q) : ∃ (v : Enz T O E → ℝ) (l h : ℕ → ℝ) (d : ℕ → Enz T O E → Prop) (dU : ℕ → Prop),
      (∀ t < T, ∀ u w : ℝ, u < w → (∀ e ∈ extS T S O E t, u ≤ v e ∧ v e ≤ w) → (0 < t → u ≤ h (t - 1) ∧ h (t - 1) ≤ w) → |h t - l t| < n t * (w - u)) ∧
      ∀ cE cT, PStrictU T (extS T S O E) W v l h d dU cE cT → (∀ e, cE e) ∧ ∀ t < T, cT t := by
  have hω : 0 < W + 1 := by linarith
  have H1 := (H.up hn hω p hpq).down hn hω (Nat.zero_le q) (T - 1 - q)
  rw [show q + (T - 1 - q) = T - 1 by omega] at H1
  obtain ⟨k, y, dK, dU, l, h, e, C⟩ := H1
  have mem := mem_shared T S O E
  refine ⟨fun j => match j with
    | .inl _ => k
    | .inr (.inl s) => e s.1.1
    | .inr (.inr _) => y, l, h, fun t j => j = .inl () ∧ dK t, dU, fun t ht u w huw hE' hU => ?_, fun cE cT N => ?_⟩
  · have h2 : O t → u ≤ e t ∧ e t ≤ w := fun ho => hE' (.inr (.inl ⟨⟨t, ht⟩, ho⟩)) (((mem t).2.1 _).2 rfl)
    refine C.w t (Nat.zero_le _) (by omega) u w huw ?_ h2 (fun hs => hE' (.inl ()) ((mem t).1.2 hs))
    by_cases ht0 : t = 0
    · subst ht0; rw [ite_eq_left rfl]
      by_cases he : E
      · exact hE' (.inr (.inr ⟨(), he⟩)) (((mem 0).2.2 _).2 rfl)
      · rw [C.ye he rfl]; exact h2 (hE.resolve_left he)
    · rw [ite_eq_right ht0]; exact hU (by omega)
  · have r := C.x (cE (.inl ())) cT ⟨fun t _ h2 h => N.m t (by omega) h, fun t _ h2 hS hd hc h => N.e t (by omega) _ ((mem t).1.2 hS) ⟨rfl, hd⟩ hc h,
      fun t _ h2 hS hd hc h => N.s t (by omega) _ ((mem t).1.2 hS) (fun hh => hd hh.2) hc h, fun t _ h2 hd hc h => N.eU t (by omega) hd hc h, fun t _ h2 hd hc h => N.sU t (by omega) hd hc h⟩
    refine ⟨fun j => ?_, fun t ht => r.1 t (Nat.zero_le _) (by omega)⟩
    rcases j with j | s | x
    · obtain ⟨t, ht, h⟩ := hS; exact r.2 ⟨t, Nat.zero_le _, by omega, h⟩
    · exact N.s s.1.1 s.1.2 _ (((mem _).2.1 s).2 rfl) (by simp) (r.1 _ (Nat.zero_le _) (by omega)) (C.se _ (Nat.zero_le _) (by omega) s.2)
    · exact N.s 0 hT _ (((mem 0).2.2 x).2 rfl) (by simp) (r.1 _ (Nat.zero_le _) (by omega)) C.sy

/-- the same on the network -/
theorem unsafe_shared (T : ℕ) (S O : ℕ → Prop) (E : Prop) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (hT : 0 < T) (hS : ∃ t < T, S t) (h0 : S 0 ∨ O 0) (hE : E ∨ O 0) (W : ℝ) (hW : 0 < W)
    (p q : ℕ) (hpq : p ≤ q) (hq : q < T) (H : HasCfg n S O E (W + 1) p q) :
    ∃ (z : (shared T S O E n hn hT hS h0).Free → ℝ) (d : Fin T → (shared T S O E n hn hT hS h0).Free → Prop),
      (shared T S O E n hn hT hS h0).Kin z ∧ (∀ l, (shared T S O E n hn hT hS h0).Forced W z d l) ∧ ∃ f, z f ≠ 0 := by
  obtain ⟨v, l, h, d, dU, hw, hF⟩ := shared_lines T S O E n hn hT hS hE W hW p q hpq hq H
  exact path_unsafeU hT W v l h d dU hw hF

/-- a tier with more than W + 1 sites, outside the span -/
theorem cfg_out {n : ℕ → ℕ} {S O : ℕ → Prop} {E : Prop} {ω : ℝ} (hω : 0 < ω) (t : ℕ) (hS : ¬ S t) (hO : O t) (ht : ¬ E → t ≠ 0) (h : ω < n t) : HasCfg n S O E ω t t := by
  obtain ⟨c, c1, c2⟩ := exists_between ((div_lt_one (by linarith : (0 : ℝ) < n t)).2 h)
  have c0 : 0 < c := (div_pos hω (by linarith)).trans c1
  rw [div_lt_iff₀ (by linarith)] at c1
  have e1 : ω * (c / ω) = c := by field_simp
  have p0 : 0 < c / ω := div_pos c0 hω
  refine ⟨0, -(c / ω), fun _ => True, fun _ => True, fun _ => -1, fun _ => 1, fun _ => c / ω, ⟨fun s h1 h2 u w huw a1 a2 _ => ?_, fun s _ _ _ => Or.inl (by rw [e1]; nlinarith), Or.inr (by rw [show 1 + ω * -(c / ω) = 1 - c by rw [mul_neg, e1]; ring]; nlinarith), one_ne_zero, fun h1 h2 => absurd h2 (ht h1),
    fun cK cT N => ⟨fun s h1 h2 => N.m s h1 h2 (by norm_num), fun ⟨s, h1, h2, h3⟩ => absurd h3 (by obtain rfl : s = t := by omega
                                                                                                   exact hS)⟩⟩⟩
  obtain rfl : s = t := by omega
  rw [ite_eq_left rfl] at a1
  have h3 : 2 < n s * (2 * (c / ω)) := by
    have : n s * (2 * (c / ω)) = 2 * (c * n s) / ω := by ring
    rw [this, lt_div_iff₀ hω]; linarith
  have h4 : (n s : ℝ) * (2 * (c / ω)) ≤ n s * (w - u) := mul_le_mul_of_nonneg_left (by linarith [a1.1, (a2 hO).2]) (by linarith)
  norm_num; linarith

/-! ### the unsafe side: values that can be reached -/

/-- tiers 0 .. t with the values h of the top forms and e of the phosphatases; every tier is explained by the tier before (U), tier 0 by K,
or has both signs; from the tier i of both signs on, (U) only.  K acts on tier 0 and on the tiers in S -/
structure Run (n : ℕ → ℕ) (S O : ℕ → Prop) (ω : ℝ) (t : ℕ) (r : Prop) (x : ℝ) (l h e : ℕ → ℝ) : Prop where
  top : h t = x
  s : ∀ u ≤ t, (u = 0 ∨ O u) → (h u + ω * e u) * e u < 0
  w0 : |h 0 - l 0| < n 0 * |1 - e 0|
  w : ∀ u < t, (S (u + 1) ∧ |h (u + 1) - l (u + 1)| < n (u + 1) * |h u - 1|) ∨ (O (u + 1) ∧ |h (u + 1) - l (u + 1)| < n (u + 1) * |h u - e (u + 1)|)
  c0 : (l 0 + 1) * h 0 < 0 ∨ (r ∧ l 0 * h 0 < 0)
  c : ∀ u < t, (l (u + 1) + h u) * h (u + 1) < 0 ∨ (S (u + 1) ∧ (l (u + 1) + 1) * h (u + 1) < 0) ∨ (r ∧ l (u + 1) * h (u + 1) < 0)
  m : r → ∃ i ≤ t, l i * h i < 0 ∧ ∀ u < t, i ≤ u → (l (u + 1) + h u) * h (u + 1) < 0

section
variable (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) {S O : ℕ → Prop} {ω : ℝ} {t : ℕ} {r : Prop}

theorem Run.next {x : ℝ} {l h e : ℕ → ℝ} (H : Run n S O ω t r x l h e) (r' : Prop) (y l' e' : ℝ)
    (hw : (S (t + 1) ∧ |y - l'| < n (t + 1) * |x - 1|) ∨ (O (t + 1) ∧ |y - l'| < n (t + 1) * |x - e'|)) (hs : (y + ω * e') * e' < 0) (hr : r → r')
    (hc : (l' + x) * y < 0 ∨ (S (t + 1) ∧ (l' + 1) * y < 0) ∨ (r' ∧ l' * y < 0)) (hm : r' → (r ∧ (l' + x) * y < 0) ∨ l' * y < 0) :
    Run n S O ω (t + 1) r' y (Function.update l (t + 1) l') (Function.update h (t + 1) y) (Function.update e (t + 1) e') := by
  have g : ∀ (f : ℕ → ℝ) (z : ℝ) u, u ≤ t → Function.update f (t + 1) z u = f u := fun f z u hu => Function.update_of_ne (by omega) _ _
  have g' : ∀ (f : ℕ → ℝ) (z : ℝ), Function.update f (t + 1) z (t + 1) = z := fun f z => Function.update_self _ _ _
  refine ⟨g' _ _, fun u hu ho => ?_, by rw [g _ _ 0 (by omega), g _ _ 0 (by omega), g _ _ 0 (by omega)]; exact H.w0, fun u hu => ?_, ?_, fun u hu => ?_, fun h1 => ?_⟩
  · rcases Nat.lt_or_eq_of_le hu with h2 | rfl
    · rw [g _ _ u (by omega), g _ _ u (by omega)]; exact H.s u (by omega) ho
    · rw [g', g']; exact hs
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hu) with h2 | rfl
    · rw [g _ _ (u + 1) (by omega), g _ _ (u + 1) (by omega), g _ _ (u + 1) (by omega), g _ _ u (by omega)]; exact H.w u h2
    · rw [g', g', g', g _ _ u le_rfl, H.top]; exact hw
  · rw [g _ _ 0 (by omega), g _ _ 0 (by omega)]; exact H.c0.imp id (fun h => ⟨hr h.1, h.2⟩)
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hu) with h2 | rfl
    · rw [g _ _ (u + 1) (by omega), g _ _ (u + 1) (by omega), g _ _ u (by omega)]; exact (H.c u h2).imp id (Or.imp id (fun h => ⟨hr h.1, h.2⟩))
    · rw [g', g', g _ _ u le_rfl, H.top]; exact hc
  · rcases hm h1 with ⟨h2, h3⟩ | h3
    · obtain ⟨i, hi, h4, h5⟩ := H.m h2
      refine ⟨i, by omega, by rw [g _ _ i hi, g _ _ i hi]; exact h4, fun u hu hiu => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hu) with h6 | rfl
      · rw [g _ _ (u + 1) (by omega), g _ _ (u + 1) (by omega), g _ _ u (by omega)]; exact h5 u h6 hiu
      · rw [g', g', g _ _ u le_rfl, H.top]; exact h3
    · exact ⟨t + 1, le_rfl, by rw [g', g']; exact h3, fun u hu hiu => by omega⟩

/-- the sizes of the negative (b = true) or positive top form that can be reached come above every number below q -/
def Reach (S O : ℕ → Prop) (ω : ℝ) (t : ℕ) (r : Prop) (b : Bool) (q : ℝ) : Prop := ∀ y < q, ∃ x, y < x ∧ ∃ l h e, Run n S O ω t r (if b then -x else x) l h e

theorem Reach.congr {n : ℕ → ℕ} {S O S' O' : ℕ → Prop} {ω : ℝ} {t : ℕ} {r : Prop} {b : Bool} {q : ℝ} (H : Reach n S O ω t r b q) (hS : ∀ u ≤ t, S u → S' u) (hO : ∀ u ≤ t, (O u ↔ O' u)) : Reach n S' O' ω t r b q := fun y hy => by
  obtain ⟨x, hx, l, h, e, R⟩ := H y hy
  refine ⟨x, hx, l, h, e, ⟨R.top, fun u hu h' => R.s u hu (h'.imp id (hO u hu).2), R.w0, fun u hu => ?_, R.c0, fun u hu => ?_, R.m⟩⟩
  · exact (R.w u hu).imp (fun h' => ⟨hS _ hu h'.1, h'.2⟩) (fun h' => ⟨(hO _ hu).1 h'.1, h'.2⟩)
  · exact (R.c u hu).imp id (Or.imp (fun h' => ⟨hS _ hu h'.1, h'.2⟩) id)

/-- one step; π: the pivot, D: the width, as functions of the old size x; the new size M may be any number between π and π + D -/
theorem Reach.step {b : Bool} {q : ℝ} (H : Reach n S O ω t r b q) (r' : Prop) (b' : Bool) (q' : ℝ) {c0 : ℝ} (hc0 : 0 ≤ c0) (hq : c0 < q) (hr : r → r') (D π : ℝ → ℝ) (hπ : ∀ x, c0 < x → 0 ≤ π x)
    (hD : ∀ x, c0 < x → ∀ M, π x < M → M < π x + D x → ∃ e D', M < π x + D' ∧ ((if b' then -M else M) + ω * e) * e < 0 ∧
      ((S (t + 1) ∧ D' = n (t + 1) * |(if b then -x else x) - 1|) ∨ (O (t + 1) ∧ D' = n (t + 1) * |(if b then -x else x) - e|)))
    (hD0 : ∀ x, c0 < x → 0 < D x) (hDc : ∀ y < q', ∃ y0 < q, ∀ x, y0 < x → c0 < x → y < π x + D x)
    (hc : ∀ x, c0 < x → ∀ l' : ℝ, (l' + (if b' then π x else -π x)) * (if b' then -1 else 1) < 0 →
      ((l' + (if b then -x else x)) * (if b' then -1 else 1) < 0 ∨ (S (t + 1) ∧ (l' + 1) * (if b' then -1 else 1) < 0) ∨ (r' ∧ l' * (if b' then -1 else 1) < 0)) ∧
      (r' → (r ∧ (l' + (if b then -x else x)) * (if b' then -1 else 1) < 0) ∨ l' * (if b' then -1 else 1) < 0)) :
    Reach n S O ω (t + 1) r' b' q' := by
  intro y hy
  obtain ⟨y0, hy0, h1⟩ := hDc y hy
  obtain ⟨x, hx, l, h, e, hR⟩ := H (max y0 c0) (max_lt hy0 hq)
  have x0 : c0 < x := (le_max_right _ _).trans_lt hx
  have h2 := h1 x ((le_max_left _ _).trans_lt hx) x0
  have h3 := hD0 x x0; have h4 := hπ x x0
  obtain ⟨M, m1, m2⟩ := exists_between (max_lt h2 (show π x < π x + D x by linarith))
  have m3 := (le_max_left _ _).trans_lt m1; have m4 := (le_max_right _ _).trans_lt m1
  have mpos : 0 < M := by linarith
  obtain ⟨e', D', d1, d2, d3⟩ := hD x x0 M m4 m2
  let c := (M - D' + π x) / 2
  have c1 : c < π x := by simp only [c]; linarith
  have c2 : M - D' < c := by simp only [c]; linarith
  refine ⟨M, m3, ?_⟩
  cases b' with
  | true =>
    simp only [ite_true] at hc d2 ⊢
    have h5 := hc x x0 (-c) (by nlinarith)
    have k : ∀ z : ℝ, z * -1 < 0 → z * -M < 0 := fun z hz => by nlinarith
    have a : |-M - -c| < D' := by rw [abs_lt]; constructor <;> linarith
    exact ⟨_, _, _, hR.next n r' (-M) (-c) e' (d3.imp (fun h => ⟨h.1, a.trans_eq h.2⟩) (fun h => ⟨h.1, a.trans_eq h.2⟩)) d2 hr (h5.1.imp (k _) (Or.imp (fun h => ⟨h.1, k _ h.2⟩) (fun h => ⟨h.1, k _ h.2⟩))) (fun h => (h5.2 h).imp (fun h => ⟨h.1, k _ h.2⟩) (k _))⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hc d2 ⊢
    have h5 := hc x x0 c (by nlinarith)
    have k : ∀ z : ℝ, z * 1 < 0 → z * M < 0 := fun z hz => by nlinarith
    have a : |M - c| < D' := by rw [abs_lt]; constructor <;> linarith
    exact ⟨_, _, _, hR.next n r' M c e' (d3.imp (fun h => ⟨h.1, a.trans_eq h.2⟩) (fun h => ⟨h.1, a.trans_eq h.2⟩)) d2 hr (h5.1.imp (k _) (Or.imp (fun h => ⟨h.1, k _ h.2⟩) (fun h => ⟨h.1, k _ h.2⟩))) (fun h => (h5.2 h).imp (fun h => ⟨h.1, k _ h.2⟩) (k _))⟩

/-- a small phosphatase of the right sign -/
theorem small_ph (hω : 0 < ω) (M d : ℝ) (hM : 0 < M) (hd : 0 < d) : ∃ y, 0 < y ∧ y < d ∧ ∀ b : Bool, ((if b then -M else M) + ω * (if b then y else -y)) * (if b then y else -y) < 0 := by
  obtain ⟨y, y0, y1⟩ := exists_between (lt_min hd (div_pos hM hω))
  have y2 := y1.trans_le (min_le_right _ _); rw [lt_div_iff₀ hω] at y2
  refine ⟨y, y0, y1.trans_le (min_le_left _ _), fun b => ?_⟩
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> nlinarith

include hn in
/-- negative → positive, or through a tier of both signs -/
theorem Reach.fromN (hS : S (t + 1)) (hω : 0 < ω) {q : ℝ} (H : Reach n S O ω t r true q) (hq : 0 < q) :
    Reach n S O ω (t + 1) r false ((n (t + 1) + 1) * q + n (t + 1)) ∧ ∀ b', Reach n S O ω (t + 1) True b' (n (t + 1) * (q + 1)) := by
  have hN : (1 : ℝ) ≤ n (t + 1) := by exact_mod_cast hn _
  have hD0 : ∀ x : ℝ, 0 < x → 0 < (n (t + 1) : ℝ) * (x + 1) := fun x hx => mul_pos (by linarith) (by linarith)
  have hD : ∀ (b' : Bool) (π : ℝ → ℝ), (∀ x, 0 < x → 0 ≤ π x) → ∀ x, 0 < x → ∀ M, π x < M → M < π x + n (t + 1) * (x + 1) → ∃ e D' : ℝ, M < π x + D' ∧ ((if b' then -M else M) + ω * e) * e < 0 ∧
      ((S (t + 1) ∧ D' = n (t + 1) * |(if true then -x else x) - 1|) ∨ (O (t + 1) ∧ D' = n (t + 1) * |(if true then -x else x) - e|)) := fun b' π hπ x hx M h1 h2 => by
    obtain ⟨y, -, -, h⟩ := small_ph hω M 1 (by linarith [hπ x hx]) one_pos
    refine ⟨_, _, h2, h b', Or.inl ⟨hS, ?_⟩⟩
    simp only [ite_true]; rw [abs_of_neg (by linarith)]; ring
  refine ⟨?_, fun b' => ?_⟩
  · refine H.step n r false _ le_rfl hq id (fun x => n (t + 1) * (x + 1)) (fun x => x) (fun x hx => hx.le) (hD _ _ fun x hx => hx.le) hD0 (fun y hy => ⟨(y - n (t + 1)) / (n (t + 1) + 1), ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)] at hx; linarith
    · simp only [ite_true, Bool.false_eq_true, ite_false] at hl ⊢; exact ⟨Or.inl hl, fun h => Or.inl ⟨h, hl⟩⟩
  · refine H.step n True b' _ le_rfl hq (fun _ => trivial) (fun x => n (t + 1) * (x + 1)) (fun _ => 0) (fun _ _ => le_rfl) (hD _ _ fun _ _ => le_rfl) hD0 (fun y hy => ⟨y / n (t + 1) - 1, ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)] at hx; linarith
    · have : l' * (if b' then -1 else 1) < 0 := by simpa using hl
      exact ⟨Or.inr (Or.inr ⟨trivial, this⟩), fun _ => Or.inr this⟩

include hn in
/-- the steps that do not use K: the sign changes, or the tier has both signs; there the phosphatase adds the factor ω / (ω - n) if the sign stays
(every size is reached if ω ≤ n) -/
theorem Reach.flip (hO : O (t + 1)) (hω0 : 0 < ω) (b : Bool) {q : ℝ} (H : Reach n S O ω t r b q) (hq : 0 < q) :
    Reach n S O ω (t + 1) r (!b) ((n (t + 1) + 1) * q) ∧ Reach n S O ω (t + 1) True (!b) (n (t + 1) * q) ∧
    ∀ q' : ℝ, 0 < q' → (ω - n (t + 1)) * q' ≤ ω * (n (t + 1) * q) → Reach n S O ω (t + 1) True b q' := by
  have hN : (1 : ℝ) ≤ n (t + 1) := by exact_mod_cast hn _
  have hD0 : ∀ x : ℝ, 0 < x → 0 < (n (t + 1) : ℝ) * x := fun x hx => mul_pos (by linarith) hx
  have hD : ∀ (π : ℝ → ℝ), (∀ x, 0 < x → 0 ≤ π x) → ∀ x, 0 < x → ∀ M, π x < M → M < π x + n (t + 1) * x → ∃ e D' : ℝ, M < π x + D' ∧ ((if (!b) then -M else M) + ω * e) * e < 0 ∧
      ((S (t + 1) ∧ D' = n (t + 1) * |(if b then -x else x) - 1|) ∨ (O (t + 1) ∧ D' = n (t + 1) * |(if b then -x else x) - e|)) := fun π hπ x hx M h1 h2 => by
    obtain ⟨y, y0, y1, h⟩ := small_ph hω0 M ((π x + n (t + 1) * x - M) / n (t + 1)) (by linarith [hπ x hx]) (div_pos (by linarith) (by linarith))
    rw [lt_div_iff₀ (by linarith)] at y1
    have yx : y < x := by by_contra hc; push Not at hc; nlinarith
    refine ⟨_, n (t + 1) * (x - y), by linarith, h (!b), Or.inr ⟨hO, ?_⟩⟩
    cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    · rw [abs_of_pos (by linarith)]
    · rw [abs_of_neg (by linarith)]; ring
  refine ⟨?_, ?_, fun q' hq' hle => ?_⟩
  · refine H.step n r (!b) _ le_rfl hq id (fun x => n (t + 1) * x) (fun x => x) (fun x hx => hx.le) (hD _ fun x hx => hx.le) hD0 (fun y hy => ⟨y / (n (t + 1) + 1), ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)] at hx; linarith
    · have : (l' + (if b then -x else x)) * (if (!b) then -1 else 1) < 0 := by cases b <;> simpa using hl
      exact ⟨Or.inl this, fun h => Or.inl ⟨h, this⟩⟩
  · refine H.step n True (!b) _ le_rfl hq (fun _ => trivial) (fun x => n (t + 1) * x) (fun _ => 0) (fun _ _ => le_rfl) (hD _ fun _ _ => le_rfl) hD0 (fun y hy => ⟨y / n (t + 1), ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)] at hx; linarith
    · have : l' * (if (!b) then -1 else 1) < 0 := by simpa using hl
      exact ⟨Or.inr (Or.inr ⟨trivial, this⟩), fun _ => Or.inr this⟩
  · refine H.step n True b _ le_rfl hq (fun _ => trivial) (fun x => q' * x / q) (fun _ => 0) (fun _ _ => le_rfl) (fun x hx M h1 h2 => ?_)
      (fun x hx => div_pos (mul_pos hq' hx) hq) (fun y hy => ⟨y * q / q', ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [zero_add, lt_div_iff₀ hq] at h2
      have h2' : M * (ω - n (t + 1)) < ω * (n (t + 1) * x) := by
        rcases le_or_gt ω (n (t + 1)) with h | h
        · have : 0 < ω * (n (t + 1) * x) := mul_pos hω0 (hD0 x hx)
          have : M * (ω - n (t + 1)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith)
          linarith
        · have k1 := mul_lt_mul_of_pos_right h2 (by linarith : 0 < ω - n (t + 1))
          have k2 := mul_le_mul_of_nonneg_right hle hx.le
          exact lt_of_mul_lt_mul_right (by linarith : M * (ω - n (t + 1)) * q < ω * (n (t + 1) * x) * q) hq.le
      have h3 : max 0 (M / n (t + 1) - x) < M / ω := max_lt (div_pos h1 hω0) (by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith), ← sub_pos]
        have : (M / ω + x) * n (t + 1) - M = (ω * (n (t + 1) * x) - M * (ω - n (t + 1))) / ω := by field_simp; ring
        rw [this]; exact div_pos (by linarith) hω0)
      obtain ⟨y, y1, y2⟩ := exists_between h3
      have y3 := (le_max_left _ _).trans_lt y1; have y4 := (le_max_right _ _).trans_lt y1
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)] at y4; rw [lt_div_iff₀ hω0] at y2
      refine ⟨if b then y else -y, n (t + 1) * (x + y), by linarith, ?_, Or.inr ⟨hO, ?_⟩⟩ <;> cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · nlinarith
      · nlinarith
      · rw [abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    · rw [div_lt_iff₀ hq']; nlinarith
    · rw [div_lt_iff₀ hq'] at hx; rw [zero_add, lt_div_iff₀ hq]; linarith
    · have : l' * (if b then -1 else 1) < 0 := by simpa using hl
      exact ⟨Or.inr (Or.inr ⟨trivial, this⟩), fun _ => Or.inr this⟩

include hn in
/-- negative → negative through K -/
theorem Reach.fromNN (hS : S (t + 1)) (hω : 0 < ω) {q : ℝ} (H : Reach n S O ω t r true q) (hq : 0 < q) (hr : ¬ r) : Reach n S O ω (t + 1) r true (1 + n (t + 1) * (q + 1)) := by
  have hN : (1 : ℝ) ≤ n (t + 1) := by exact_mod_cast hn _
  refine H.step n r true _ le_rfl hq id (fun x => n (t + 1) * (x + 1)) (fun _ => 1) (fun _ _ => zero_le_one) (fun x hx M h1 h2 => ?_) (fun x hx => mul_pos (by linarith) (by linarith))
    (fun y hy => ⟨(y - 1) / n (t + 1) - 1, ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
  · obtain ⟨y, -, -, h⟩ := small_ph hω M 1 (by linarith) one_pos
    refine ⟨_, _, h2, h true, Or.inl ⟨hS, ?_⟩⟩
    simp only [ite_true]; rw [abs_of_neg (by linarith)]; ring
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)] at hx; linarith
  · simp only [ite_true] at hl ⊢; exact ⟨Or.inr (Or.inl ⟨hS, hl⟩), fun h => absurd h hr⟩

include hn in
/-- positive → negative, or through a tier of both signs, on a tier with K and without an own enzyme -/
theorem Reach.fromPK (hS : S (t + 1)) (hω : 0 < ω) {q : ℝ} (H : Reach n S O ω t r false q) (hq : 1 < q) :
    Reach n S O ω (t + 1) r true ((n (t + 1) + 1) * q - n (t + 1)) ∧ ∀ b', Reach n S O ω (t + 1) True b' (n (t + 1) * (q - 1)) := by
  have hN : (1 : ℝ) ≤ n (t + 1) := by exact_mod_cast hn _
  have hD0 : ∀ x : ℝ, 1 < x → 0 < (n (t + 1) : ℝ) * (x - 1) := fun x hx => mul_pos (by linarith) (by linarith)
  have hD : ∀ (b' : Bool) (π : ℝ → ℝ), (∀ x, 1 < x → 0 ≤ π x) → ∀ x, 1 < x → ∀ M, π x < M → M < π x + n (t + 1) * (x - 1) → ∃ e D' : ℝ, M < π x + D' ∧ ((if b' then -M else M) + ω * e) * e < 0 ∧
      ((S (t + 1) ∧ D' = n (t + 1) * |(if false then -x else x) - 1|) ∨ (O (t + 1) ∧ D' = n (t + 1) * |(if false then -x else x) - e|)) := fun b' π hπ x hx M h1 h2 => by
    obtain ⟨y, -, -, h⟩ := small_ph hω M 1 (by linarith [hπ x hx]) one_pos
    refine ⟨_, _, h2, h b', Or.inl ⟨hS, ?_⟩⟩
    simp only [Bool.false_eq_true, ite_false]; rw [abs_of_pos (by linarith)]
  refine ⟨?_, fun b' => ?_⟩
  · refine H.step n r true _ zero_le_one hq id (fun x => n (t + 1) * (x - 1)) (fun x => x) (fun x hx => by linarith) (hD _ _ fun x hx => by linarith) hD0 (fun y hy => ⟨(y + n (t + 1)) / (n (t + 1) + 1), ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)] at hx; linarith
    · simp only [ite_true, Bool.false_eq_true, ite_false] at hl ⊢; exact ⟨Or.inl hl, fun h => Or.inl ⟨h, hl⟩⟩
  · refine H.step n True b' _ zero_le_one hq (fun _ => trivial) (fun x => n (t + 1) * (x - 1)) (fun _ => 0) (fun _ _ => le_rfl) (hD _ _ fun _ _ => le_rfl) hD0 (fun y hy => ⟨y / n (t + 1) + 1, ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by linarith)]; linarith
    · rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by linarith)] at hx; linarith
    · have : l' * (if b' then -1 else 1) < 0 := by simpa using hl
      exact ⟨Or.inr (Or.inr ⟨trivial, this⟩), fun _ => Or.inr this⟩

theorem Reach.max {b : Bool} {q q' : ℝ} (h : Reach n S O ω t r b q) (h' : Reach n S O ω t r b q') : Reach n S O ω t r b (max q q') := fun y hy => by
  rcases lt_max_iff.1 hy with h1 | h1; exacts [h y h1, h' y h1]

include hn in
/-- tier 0 -/
theorem reach0 (hω0 : 0 < ω) : Reach n S O ω 0 False true (1 + n 0) ∧ Reach n S O ω 0 True true (n 0) ∧ (∀ q' : ℝ, 0 < q' → (ω - n 0) * q' ≤ ω * n 0 → Reach n S O ω 0 True false q') := by
  have hN : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
  -- a negative form of size x with the pivot π
  have neg : ∀ (r : Prop) (π : ℝ), 0 ≤ π → (∀ l x : ℝ, 0 < x → -π < l → (l + 1) * -x < 0 ∨ (r ∧ l * -x < 0)) → (∀ l x : ℝ, 0 < x → -π < l → r → l * -x < 0) → Reach n S O ω 0 r true (π + n 0) := fun r π hπ h1 h2 y hy => by
    obtain ⟨x, x1, x2⟩ := exists_between (max_lt hy (by linarith : π < π + n 0))
    have x3 := (le_max_left _ _).trans_lt x1; have x4 := (le_max_right _ _).trans_lt x1
    have x0 : 0 < x := by linarith
    obtain ⟨z, z0, z1, h⟩ := small_ph hω0 x ((π + n 0 - x) / (2 * n 0)) x0 (div_pos (by linarith) (by linarith))
    rw [lt_div_iff₀ (by linarith)] at z1
    have hl : -π < -((x + π - n 0 * (1 - z)) / 2) := by linarith
    refine ⟨x, x3, fun _ => -((x + π - n 0 * (1 - z)) / 2), fun _ => -x, fun _ => z, ⟨by simp, fun u _ _ => h true, ?_, fun u hu => by omega, h1 _ _ x0 hl, fun u hu => by omega, fun hr => ⟨0, le_rfl, h2 _ _ x0 hl hr, fun u hu => by omega⟩⟩⟩
    rw [abs_of_pos (by nlinarith : 0 < 1 - z), abs_lt]; constructor <;> linarith
  refine ⟨neg False 1 zero_le_one (fun l x hx hl => Or.inl (by nlinarith)) (fun _ _ _ _ h => h.elim), ?_, fun q' hq' hle y hy => ?_⟩
  · have := neg True 0 le_rfl (fun l x hx hl => Or.inr ⟨trivial, by nlinarith⟩) (fun l x hx hl _ => by nlinarith)
    rwa [zero_add] at this
  · obtain ⟨M, m1, m2⟩ := exists_between (max_lt hy hq')
    have m3 := (le_max_left _ _).trans_lt m1; have m4 := (le_max_right _ _).trans_lt m1
    replace m2 : M * (ω - n 0) < ω * n 0 := by
      rcases le_or_gt ω (n 0) with h | h
      · have : 0 < ω * n 0 := by positivity
        have : M * (ω - n 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos m4.le (by linarith)
        linarith
      · have := mul_lt_mul_of_pos_right m2 (by linarith : 0 < ω - n 0); linarith
    have h3 : max 0 (M / n 0 - 1) < M / ω := max_lt (div_pos m4 hω0) (by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith), ← sub_pos]
      have : (M / ω + 1) * n 0 - M = (ω * n 0 - M * (ω - n 0)) / ω := by field_simp; ring
      rw [this]; exact div_pos (by linarith) hω0)
    obtain ⟨z, y1, y2⟩ := exists_between h3
    have y3 := (le_max_left _ _).trans_lt y1; have y4 := (le_max_right _ _).trans_lt y1
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)] at y4; rw [lt_div_iff₀ hω0] at y2
    refine ⟨M, m3, fun _ => (M - n 0 * (1 + z)) / 2, fun _ => M, fun _ => -z, ⟨by simp, fun u _ _ => by nlinarith, ?_, fun u hu => by omega, Or.inr ⟨trivial, by nlinarith⟩, fun u hu => by omega, fun _ => ⟨0, le_rfl, by nlinarith, fun u hu => by omega⟩⟩⟩
    rw [abs_of_pos (by linarith : 0 < 1 - -z), abs_lt]; constructor <;> linarith
end

/-- a reached value above W + 1 on the last tier of the span -/
theorem cfg_span {n : ℕ → ℕ} (hn : ∀ t, 1 ≤ n t) {a b : ℕ} (hab : a < b) {S O : ℕ → Prop} {E : Prop} (Sa : S a) (Sb : S b) {ω : ℝ} (q : ℝ) (hq : ω < q)
    (H : Reach (fun t => n (a + t)) (fun t => S (a + t)) (fun t => O (a + t)) ω (b - a) True true q) : HasCfg n S O E ω a b := by
  obtain ⟨x, hx, l, h, e, R⟩ := H ω hq
  have hN : ∀ u, (0 : ℝ) < n u := fun u => by exact_mod_cast hn u
  have ab : ∀ u w p q : ℝ, u ≤ p ∧ p ≤ w → u ≤ q ∧ q ≤ w → |p - q| ≤ w - u := fun u w p q a b => abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
  have top : h (b - a) = -x := by have := R.top; simpa using this
  obtain ⟨i, hi, h1, h2⟩ := R.m trivial
  have hhq : h (b - a) ≠ 0 := by
    rcases Nat.lt_or_eq_of_le hi with h3 | h3
    · have := h2 (b - a - 1) (by omega) (by omega); rw [show b - a - 1 + 1 = b - a by omega] at this
      intro h0; rw [h0] at this; simp at this
    · rw [← h3]; intro h0; rw [h0] at h1; simp at h1
  refine ⟨1, e 0, fun t => t ≠ b, fun _ => True, fun t => l (t - a), fun t => h (t - a), fun t => e (t - a), ⟨fun t t1 t2 u w huw a1 a2 a3 => ?_, fun t t1 t2 ho => Or.inr (R.s _ (by omega) (Or.inr (by rwa [show a + (t - a) = t by omega]))), Or.inr (by simpa using R.s 0 (Nat.zero_le _) (Or.inl rfl)), hhq, fun _ _ => by simp, fun cK cT N => ?_⟩⟩
  · rcases Nat.lt_or_eq_of_le t1 with h0 | rfl
    · rw [ite_eq_right (by omega)] at a1
      have k := R.w (t - a - 1) (by omega)
      simp only [show t - a - 1 + 1 = t - a by omega, show a + (t - a) = t by omega, show t - 1 - a = t - a - 1 by omega] at k a1
      rcases k with ⟨hS, k⟩ | ⟨hO, k⟩
      · exact k.trans_le (mul_le_mul_of_nonneg_left (ab u w _ 1 a1 (a3 hS)) (hN _).le)
      · exact k.trans_le (mul_le_mul_of_nonneg_left (ab u w _ _ a1 (a2 hO)) (hN _).le)
    · have k := R.w0; rw [ite_eq_left rfl] at a1; simp only [Nat.sub_self, Nat.add_zero] at k ⊢
      exact k.trans_le (mul_le_mul_of_nonneg_left (ab u w 1 _ (a3 Sa) a1) (hN _).le)
  · have sh : ∀ t, a + t - a = t := fun t => by omega
    have sh' : ∀ t, a + t + 1 - a = t + 1 := fun t => by omega
    have Ti : cT (a + i) := N.m (a + i) (by omega) (by omega) (by simp only [sh]; exact h1)
    have up : ∀ t, i ≤ t → t ≤ b - a → cT (a + t) := by
      intro t hit
      induction t, hit using Nat.le_induction with
      | base => intro _; exact Ti
      | succ t hit ih => intro ht; exact N.eU (a + t) (by omega) (by omega) trivial (ih (by omega)) (Or.inl (by simp only [sh, sh']; exact h2 t (by omega) hit))
    have hK : cK := N.sK b (by omega) le_rfl Sb (by simp) (by have := up (b - a) hi le_rfl; rwa [show a + (b - a) = b by omega] at this) (Or.inr (by rw [top]; linarith))
    have all : ∀ t ≤ b - a, cT (a + t) := by
      intro t
      induction t with
      | zero =>
        intro _
        rcases R.c0 with h | ⟨_, h⟩
        · exact N.eK a le_rfl hab.le Sa (by omega) hK (Or.inl (by simpa using h))
        · exact N.m a le_rfl hab.le (by simpa using h)
      | succ t ih =>
        intro ht
        rcases R.c t (by omega) with h | ⟨hs, h⟩ | ⟨_, h⟩
        · exact N.eU (a + t) (by omega) (by omega) trivial (ih (by omega)) (Or.inl (by simp only [sh, sh']; exact h))
        · by_cases hi' : i ≤ t + 1
          · exact up _ hi' ht
          · exact N.eK (a + (t + 1)) (by omega) (by omega) hs (by omega) hK (Or.inl (by simp only [sh]; exact h))
        · exact N.m (a + (t + 1)) (by omega) (by omega) (by simp only [sh]; exact h)
    exact ⟨fun t t1 t2 => by have := all (t - a) (by omega); rwa [show a + (t - a) = t by omega] at this, fun _ => hK⟩

end EL.Gen
