/-
  **The modules**: a certificate and, below the threshold, a witness for each kind.
    * one tier with any enzymes: safe for W ≥ n - 1.  A tier that is explained has both signs, and explains all its enzymes; so all of them lie in
      [-hi/ω, -lo/ω], and the tier is less than n (hi - lo)/ω ≤ hi - lo wide unless it is 0;
    * two tiers with the same two enzymes: W* = n + n' - 1.  With enzymes a > 0 > -b one tier must be more than ω a wide and the other more than ω b,
      while they are less than n (a + b) and n' (a + b) wide;
    * a run of tiers with one phosphatase: the numbers of Theorem 20.
  `Theorem12_modules`: the threshold of a connected network that is put together from modules is the largest threshold of a module.
-/
import EnzymeLoadingLean.OneP

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

variable {τ ε : Type} [DecidableEq τ] [DecidableEq ε] {A : Arch τ ε}

/-! ### one tier -/

theorem tier_cert (W : ℝ) (hW : 0 < W) (t : τ) (hs : ∀ i k, Sum.inr ⟨t, k⟩ ∉ A.act t i) (hn : (A.n t : ℝ) - 1 ≤ W) : A.Cert W {t} := by
  intro z lo hi hK hlh hC
  have hω : 0 < W + 1 := by linarith
  obtain ⟨hb, k, k', e1, e2⟩ := hlh t (mem_singleton_self t)
  -- the tier has both signs
  have mix : lo t ≤ 0 ∧ 0 ≤ hi t := by
    by_contra h
    exact hC (fun _ => False) ⟨fun _ _ _ _ h => h, fun t' ht h1 h2 _ => by obtain rfl := mem_singleton.1 ht; exact h ⟨h1, h2⟩, fun _ _ _ _ _ h _ _ => h, fun _ _ _ _ _ h _ => h 0⟩
      (.inr ⟨t, 0⟩) (Or.inl ⟨t, mem_singleton_self t, 0, rfl⟩)
  -- it explains all its enzymes
  have own : ∀ i, ∀ e ∈ A.act t i, Sr (W + 1) (lo t) (hi t) (z e) := fun i e he => by
    refine (hC (fun f => (∃ k, f = .inr ⟨t, k⟩) ∨ Sr (W + 1) (lo t) (hi t) (z f)) ⟨fun t' ht _ k' _ => ?_, fun t' ht _ _ k' => ?_, fun t' ht _ _ _ _ _ k' => ?_, fun t' ht _ _ _ _ h => ?_⟩ e
      (Or.inr ⟨t, mem_singleton_self t, i, he⟩)).resolve_left (fun ⟨k, hk⟩ => hs i k (hk ▸ he))
    all_goals obtain rfl := mem_singleton.1 ht
    exacts [Or.inl ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩, Or.inr h]
  have hull : ∀ i, ∀ e ∈ A.act t i, -hi t / (W + 1) ≤ z e ∧ z e ≤ -lo t / (W + 1) := fun i e he => by
    rw [div_le_iff₀ hω, le_div_iff₀ hω]
    rcases own i e he with ⟨a, b⟩ | ⟨a, b⟩
    · have := mul_nonneg a hω.le; constructor <;> linarith [mix.2]
    · have := mul_nonneg (neg_nonneg.2 a) hω.le; constructor <;> linarith [mix.1]
  have h0 : hi t - lo t ≤ 0 := by
    by_contra hc; push Not at hc
    have h1 := tier_lt z t (-hi t / (W + 1)) (-lo t / (W + 1)) (by rw [div_lt_div_iff_of_pos_right hω]; linarith) (fun i => hK t (mem_singleton_self t) i _ _ (by rw [div_lt_div_iff_of_pos_right hω]; linarith) (hull i)) k k'
    rw [← e1, ← e2, show -lo t / (W + 1) - -hi t / (W + 1) = (hi t - lo t) / (W + 1) by ring, ← mul_div_assoc, lt_div_iff₀ hω] at h1
    linarith [mul_le_mul_of_nonneg_right (show (A.n t : ℝ) ≤ W + 1 by linarith) hc.le]
  have l0 : lo t = 0 := by linarith [mix.1, mix.2]
  have h0 : hi t = 0 := by linarith [mix.1, mix.2]
  rintro f (⟨t', ht, j, rfl⟩ | ⟨t', ht, i, he⟩) <;> obtain rfl := mem_singleton.1 ht
  · have := hb j; rw [l0, h0] at this; exact le_antisymm this.2 this.1
  · have := hull i f he; rw [l0, h0] at this; simp at this; exact le_antisymm this.2 this.1

/-- two enzymes with the laws of a tier -/
def two (e p : A.Free) : Fin 2 → A.Free := fun j => if j = 0 then e else p
theorem two_xi {e p : A.Free} (h : A.lw e ≠ A.lw p) : ∀ j j', A.lw (two e p j) = A.lw (two e p j') → j = j' := by
  intro j j'; fin_cases j <;> fin_cases j' <;> simp [two, h, Ne.symm h]
theorem two_out {e p : A.Free} {l : ε ⊕ τ} (h1 : A.lw e ≠ l) (h2 : A.lw p ≠ l) : ∀ j, A.lw (two e p j) ≠ l := by
  intro j; fin_cases j <;> simp [two, h1, h2]

theorem tier_wit (W : ℝ) (hW : 0 < W) (t : τ) (e p : A.Free) (ha : ∀ i, A.act t i = {e, p}) (hl : A.lw e ≠ A.lw p) (h1 : A.lw e ≠ .inr t) (h2 : A.lw p ≠ .inr t) (hlt : W < (A.n t : ℝ) - 1) :
    ∃ T z d, Wit A W T z d := by
  have P : PathIn A 1 (fun _ => A.n t) extKP (fun _ => t) (two e p) := ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => rfl, fun u i f => by
    rw [ha]; simp [extKP, two, show u = 0 from Subsingleton.elim _ _], two_xi hl, fun j _ => two_out h1 h2 j, fun j => ⟨0, one_pos, by fin_cases j <;> simp [extKP]⟩⟩
  obtain ⟨c, c1, c2⟩ := exists_between (show W + 1 < A.n t by linarith)
  refine ⟨_, path_wit P one_pos W (fun e => if e = 0 then 1 else -1) (fun _ => c) (fun _ => -c) (fun _ _ => False) (fun _ => False) (fun t ht u w huw hE _ => ?_) (fun cE cT H => ?_)⟩
  · have a := hE 0 (by simp [extKP]); have b := hE 1 (by simp [extKP])
    simp only [ite_true, one_ne_zero, ite_false] at a b
    exact width_of _ 1 (-1) u w _ (by linarith) a b (by linarith) (by linarith)
  · have T0 : cT 0 := H.m 0 one_pos (by nlinarith)
    refine ⟨fun e => ?_, fun t ht => by obtain rfl : t = 0 := by omega
                                        exact T0⟩
    fin_cases e
    · exact H.s 0 one_pos 0 (by simp [extKP]) (by simp) T0 (Or.inr (by simp; linarith))
    · exact H.s 0 one_pos 1 (by simp [extKP]) (by simp) T0 (Or.inl (by simp; linarith))

/-! ### twins -/

/-- two tiers with both signs explain x and y between them -/
theorem twin_mixed (ω N N' l h l' h' x y : ℝ) (hN : 1 ≤ N) (hN' : 1 ≤ N') (hω : N + N' ≤ ω) (m : l ≤ 0 ∧ 0 ≤ h) (m' : l' ≤ 0 ∧ 0 ≤ h')
    (w : ∀ u v : ℝ, u < v → (u ≤ x ∧ x ≤ v) → (u ≤ y ∧ y ≤ v) → h - l < N * (v - u)) (w' : ∀ u v : ℝ, u < v → (u ≤ x ∧ x ≤ v) → (u ≤ y ∧ y ≤ v) → h' - l' < N' * (v - u))
    (sx : Sr ω l h x) (sy : Sr ω l' h' y) : x = 0 ∧ y = 0 := by
  have ω0 : 0 < ω := by linarith
  have bx : ω * |x| ≤ h - l := by
    rcases sx with ⟨a, b⟩ | ⟨a, b⟩ <;> [rw [abs_of_nonneg a]; rw [abs_of_nonpos a]] <;> linarith [m.1, m.2]
  have bz : ω * |y| ≤ h' - l' := by
    rcases sy with ⟨a, b⟩ | ⟨a, b⟩ <;> [rw [abs_of_nonneg a]; rw [abs_of_nonpos a]] <;> linarith [m'.1, m'.2]
  by_contra hne
  have p : 0 < |x| + |y| := by
    rcases not_and_or.1 hne with h | h
    · linarith [abs_pos.2 h, abs_nonneg y]
    · linarith [abs_pos.2 h, abs_nonneg x]
  -- an interval of length |x| + |y| or max |x| |y| contains both
  rcases le_total 0 x with a | a <;> rcases le_total 0 y with b | b
  all_goals first | rw [abs_of_nonneg a] at bx p | rw [abs_of_nonpos a] at bx p
  all_goals first | rw [abs_of_nonneg b] at bz p | rw [abs_of_nonpos b] at bz p
  · rcases le_total y x with c | c
    · have := w 0 x (by linarith) ⟨a, le_rfl⟩ ⟨b, c⟩; nlinarith
    · have := w' 0 y (by linarith) ⟨a, c⟩ ⟨b, le_rfl⟩; nlinarith
  · have h1 := w y x (by linarith) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
    have h2 := w' y x (by linarith) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
    nlinarith
  · have h1 := w x y (by linarith) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    have h2 := w' x y (by linarith) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    nlinarith
  · rcases le_total y x with c | c
    · have := w' y 0 (by linarith) ⟨c, a⟩ ⟨le_rfl, b⟩; nlinarith
    · have := w x 0 (by linarith) ⟨le_rfl, a⟩ ⟨c, b⟩; nlinarith

/-- a tier l', h' of one sign that x explains, and that explains y -/
theorem twin_one (ω N N' l h l' h' x y : ℝ) (hN : 1 ≤ N) (hN' : 1 ≤ N') (hω : N + N' ≤ ω) (m : l ≤ 0 ∧ 0 ≤ h) (lh : l' ≤ h')
    (w : ∀ u v : ℝ, u < v → (u ≤ x ∧ x ≤ v) → (u ≤ y ∧ y ≤ v) → h - l < N * (v - u)) (w' : ∀ u v : ℝ, u < v → (u ≤ x ∧ x ≤ v) → (u ≤ y ∧ y ≤ v) → h' - l' < N' * (v - u))
    (sx : Sr ω l h x) (ex : Er l' h' x) (sy : Sr ω l h y ∨ Sr ω l' h' y) : False := by
  have ω0 : 0 < ω := by linarith
  rcases sy with sy | sy
  · have := (own_zero N ω l h x y hN (by linarith) m.1 m.2 sx sy (fun u v huv a b _ => w u v huv a b)).2.2.1
    rcases ex with e | e <;> linarith [e.2.1]
  · rcases ex with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · -- the tier is negative, x > 0, so y ≥ 0
      have b : ω * x ≤ h - l := by rcases sx with ⟨a, b⟩ | ⟨a, b⟩ <;> [linarith [m.2]; linarith]
      rcases sy with ⟨a, c⟩ | ⟨a, c⟩
      · rcases le_total y x with d | d
        · have := w 0 x e2 ⟨e2.le, le_rfl⟩ ⟨a, d⟩; nlinarith
        · rcases d.eq_or_lt with d | d
          · have := w 0 x e2 ⟨e2.le, le_rfl⟩ ⟨a, d.ge⟩; nlinarith
          · have := w' x y d ⟨le_rfl, d.le⟩ ⟨d.le, le_rfl⟩; nlinarith [mul_le_mul_of_nonneg_right hN' e2.le]
      · nlinarith [mul_nonneg ω0.le (neg_nonneg.2 a)]
    · have b : ω * -x ≤ h - l := by rcases sx with ⟨a, b⟩ | ⟨a, b⟩ <;> [linarith; linarith [m.1]]
      rcases sy with ⟨a, c⟩ | ⟨a, c⟩
      · nlinarith [mul_nonneg ω0.le a]
      · rcases le_total x y with d | d
        · have := w x 0 e2 ⟨le_rfl, e2.le⟩ ⟨d, a⟩; nlinarith
        · rcases d.eq_or_lt with d | d
          · have := w x 0 e2 ⟨le_rfl, e2.le⟩ ⟨d.ge, a⟩; nlinarith
          · have := w' y x d ⟨d.le, le_rfl⟩ ⟨le_rfl, d.le⟩; nlinarith [mul_le_mul_of_nonneg_right hN' (neg_nonneg.2 e2.le)]

/-- the numbers of twins: tiers l, h and l', h' with the enzymes x and y -/
theorem twin_core (ω N N' l h l' h' x y : ℝ) (hN : 1 ≤ N) (hN' : 1 ≤ N') (hω : N + N' ≤ ω) (lh : l ≤ h) (lh' : l' ≤ h')
    (w : ∀ u v : ℝ, u < v → (u ≤ x ∧ x ≤ v) → (u ≤ y ∧ y ≤ v) → h - l < N * (v - u)) (w' : ∀ u v : ℝ, u < v → (u ≤ x ∧ x ≤ v) → (u ≤ y ∧ y ≤ v) → h' - l' < N' * (v - u))
    (cl : ∀ c c' cx cy : Prop, (l ≤ 0 → 0 ≤ h → c) → (l' ≤ 0 → 0 ≤ h' → c') → (cx → Er l h x → c) → (cy → Er l h y → c) → (cx → Er l' h' x → c') → (cy → Er l' h' y → c') →
      (c → Sr ω l h x → cx) → (c → Sr ω l h y → cy) → (c' → Sr ω l' h' x → cx) → (c' → Sr ω l' h' y → cy) → c ∧ c' ∧ cx ∧ cy) : x = 0 ∧ y = 0 := by
  have w1 : ∀ u v : ℝ, u < v → (u ≤ y ∧ y ≤ v) → (u ≤ x ∧ x ≤ v) → h - l < N * (v - u) := fun u v a b c => w u v a c b
  have w1' : ∀ u v : ℝ, u < v → (u ≤ y ∧ y ≤ v) → (u ≤ x ∧ x ≤ v) → h' - l' < N' * (v - u) := fun u v a b c => w' u v a c b
  have hω' : N' + N ≤ ω := by linarith
  have some : (l ≤ 0 ∧ 0 ≤ h) ∨ (l' ≤ 0 ∧ 0 ≤ h') := by
    by_contra hc
    exact (cl False False False False (fun a b => hc (Or.inl ⟨a, b⟩)) (fun a b => hc (Or.inr ⟨a, b⟩)) (fun h _ => h) (fun h _ => h) (fun h _ => h) (fun h _ => h) (fun h _ => h) (fun h _ => h) (fun h _ => h) (fun h _ => h)).1
  -- what a tier with both signs explains, when the other tier has one sign
  have one : ∀ (N N' l h l' h' : ℝ), 1 ≤ N → 1 ≤ N' → N + N' ≤ ω → l' ≤ h' → (l ≤ 0 ∧ 0 ≤ h) → ¬ (l' ≤ 0 ∧ 0 ≤ h') →
      (∀ u v : ℝ, u < v → (u ≤ x ∧ x ≤ v) → (u ≤ y ∧ y ≤ v) → h - l < N * (v - u)) → (∀ u v : ℝ, u < v → (u ≤ x ∧ x ≤ v) → (u ≤ y ∧ y ≤ v) → h' - l' < N' * (v - u)) →
      (∀ c' cx cy : Prop, (cx → Er l' h' x → c') → (cy → Er l' h' y → c') → (Sr ω l h x → cx) → (Sr ω l h y → cy) → (c' → Sr ω l' h' x → cx) → (c' → Sr ω l' h' y → cy) → c' ∧ cx ∧ cy) → False := by
    intro N N' l h l' h' hN hN' hω lh m _ w w' cl
    obtain ⟨a, b, c⟩ := cl ((Sr ω l h x ∧ Er l' h' x) ∨ (Sr ω l h y ∧ Er l' h' y)) (Sr ω l h x ∨ (Sr ω l h y ∧ Er l' h' y ∧ Sr ω l' h' x)) (Sr ω l h y ∨ (Sr ω l h x ∧ Er l' h' x ∧ Sr ω l' h' y))
      (fun h e => h.elim (fun h => Or.inl ⟨h, e⟩) (fun h => Or.inr ⟨h.1, h.2.1⟩)) (fun h e => h.elim (fun h => Or.inr ⟨h, e⟩) (fun h => Or.inl ⟨h.1, h.2.1⟩)) Or.inl Or.inl
      (fun h s => h.elim (fun h => Or.inl h.1) (fun h => Or.inr ⟨h.1, h.2, s⟩)) (fun h s => h.elim (fun h => Or.inr ⟨h.1, h.2, s⟩) (fun h => Or.inl h.1))
    rcases a with ⟨s, e⟩ | ⟨s, e⟩
    · exact twin_one ω N N' l h l' h' x y hN hN' hω m lh w w' s e (c.imp id (fun h => h.2.2))
    · exact twin_one ω N N' l h l' h' y x hN hN' hω m lh (fun u v a b c => w u v a c b) (fun u v a b c => w' u v a c b) s e (b.imp id (fun h => h.2.2))
  by_cases m : l ≤ 0 ∧ 0 ≤ h <;> by_cases m' : l' ≤ 0 ∧ 0 ≤ h'
  · obtain ⟨_, _, a, b⟩ := cl True True (Sr ω l h x ∨ Sr ω l' h' x) (Sr ω l h y ∨ Sr ω l' h' y) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ => Or.inl) (fun _ => Or.inl) (fun _ => Or.inr) (fun _ => Or.inr)
    rcases a with a | a <;> rcases b with b | b
    · have r := own_zero N ω l h x y hN (by linarith) m.1 m.2 a b (fun u v huv a b _ => w u v huv a b); exact ⟨r.2.2.1, r.2.2.2⟩
    · exact twin_mixed ω N N' l h l' h' x y hN hN' hω m m' w w' a b
    · exact twin_mixed ω N' N l' h' l h x y hN' hN hω' m' m w' w a b
    · have r := own_zero N' ω l' h' x y hN' (by linarith) m'.1 m'.2 a b (fun u v huv a b _ => w' u v huv a b); exact ⟨r.2.2.1, r.2.2.2⟩
  · exact (one N N' l h l' h' hN hN' hω lh' m m' w w' (fun c' cx cy a b c d e f => (cl True c' cx cy (fun _ _ => trivial) (fun a b => absurd ⟨a, b⟩ m') (fun _ _ => trivial) (fun _ _ => trivial) a b (fun _ => c) (fun _ => d) e f).2)).elim
  · exact (one N' N l' h' l h hN' hN hω' lh m' m w' w (fun c cx cy a b c1 d e f => by
      have r := cl c True cx cy (fun a b => absurd ⟨a, b⟩ m) (fun _ _ => trivial) a b (fun _ _ => trivial) (fun _ _ => trivial) e f (fun _ => c1) (fun _ => d); exact ⟨r.1, r.2.2⟩)).elim
  · exact (some.elim m m').elim

theorem twins_cert (W : ℝ) (hW : 0 < W) (t t' : τ) (e p : A.Free) (T : A.Twins t t' e p) (hn : (A.n t : ℝ) + A.n t' - 1 ≤ W) : A.Cert W {t, t'} := by
  intro z lo hi hK hlh hC
  have m1 : t ∈ ({t, t'} : Finset τ) := by simp
  have m2 : t' ∈ ({t, t'} : Finset τ) := by simp
  obtain ⟨o1, o2, o3, o4⟩ := T.out
  have width : ∀ s ∈ ({t, t'} : Finset τ), (∀ i, A.act s i = {e, p}) → ∀ u v : ℝ, u < v → (u ≤ z e ∧ z e ≤ v) → (u ≤ z p ∧ z p ≤ v) → hi s - lo s < A.n s * (v - u) := fun s hs ha u v huv h1 h2 => by
    obtain ⟨_, k, k', e1, e2⟩ := hlh s hs
    rw [e1, e2]
    exact tier_lt z s u v huv (fun i => hK s hs i u v huv (fun f hf => by rw [ha i] at hf; rcases mem_insert.1 hf with rfl | hf; exacts [h1, mem_singleton.1 hf ▸ h2])) k k'
  have hn1 : ∀ s, (1 : ℝ) ≤ A.n s := fun s => by exact_mod_cast A.hn s
  have lh : ∀ s ∈ ({t, t'} : Finset τ), lo s ≤ hi s := fun s hs => ((hlh s hs).1 0).1.trans ((hlh s hs).1 0).2
  have key : z e = 0 ∧ z p = 0 := by
    refine twin_core (W + 1) (A.n t) (A.n t') (lo t) (hi t) (lo t') (hi t') (z e) (z p) (hn1 _) (hn1 _) (by linarith) (lh _ m1) (lh _ m2) (width t m1 T.act) (width t' m2 T.act')
      (fun c c' cx cy a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => ?_)
    let C : A.Free → Prop := fun f => if A.lw f = .inr t then c else if A.lw f = .inr t' then c' else if A.lw f = A.lw e then cx else if A.lw f = A.lw p then cy else True
    have Ct : ∀ k, C (.inr ⟨t, k⟩) = c := fun k => ite_eq_left (show A.lw (.inr ⟨t, k⟩) = .inr t from rfl)
    have Ct' : ∀ k, C (.inr ⟨t', k⟩) = c' := fun k => by
      show (if (.inr t' : ε ⊕ τ) = .inr t then c else if (.inr t' : ε ⊕ τ) = .inr t' then c' else _) = c'
      rw [ite_eq_right (by simpa using T.ne.symm), ite_eq_left rfl]
    have Ce : C e = cx := by simp only [C]; rw [ite_eq_right o1, ite_eq_right o2, ite_eq_left trivial]
    have Cp : C p = cy := by simp only [C]; rw [ite_eq_right o3, ite_eq_right o4, ite_eq_right T.laws.symm, ite_eq_left trivial]
    have r := hC C ⟨fun s hs k k' h => ?_, fun s hs h1 h2 k => ?_, fun s hs i f hf h h' k => ?_, fun s hs i f hf h h' => ?_⟩
    · have q1 := r (.inr ⟨t, 0⟩) (Or.inl ⟨t, m1, 0, rfl⟩); have q2 := r (.inr ⟨t', 0⟩) (Or.inl ⟨t', m2, 0, rfl⟩)
      have q3 := r e (Or.inr ⟨t, m1, ⟨0, A.hn t⟩, by rw [T.act]; simp⟩); have q4 := r p (Or.inr ⟨t, m1, ⟨0, A.hn t⟩, by rw [T.act]; simp⟩)
      rw [Ct] at q1; rw [Ct'] at q2; rw [Ce] at q3; rw [Cp] at q4
      exact ⟨q1, q2, q3, q4⟩
    all_goals rcases mem_insert.1 hs with rfl | hs' <;> [skip; obtain rfl := mem_singleton.1 hs']
    · rw [Ct] at h ⊢; exact h
    · rw [Ct'] at h ⊢; exact h
    · rw [Ct]; exact a1 h1 h2
    · rw [Ct']; exact a2 h1 h2
    · rw [Ct]; rw [T.act] at hf; rcases mem_insert.1 hf with rfl | hf <;> [skip; obtain rfl := mem_singleton.1 hf]
      · rw [Ce] at h; exact a3 h h'
      · rw [Cp] at h; exact a4 h h'
    · rw [Ct']; rw [T.act'] at hf; rcases mem_insert.1 hf with rfl | hf <;> [skip; obtain rfl := mem_singleton.1 hf]
      · rw [Ce] at h; exact a5 h h'
      · rw [Cp] at h; exact a6 h h'
    · have h0 := h 0; rw [Ct] at h0; rw [T.act] at hf; rcases mem_insert.1 hf with rfl | hf <;> [skip; obtain rfl := mem_singleton.1 hf]
      · rw [Ce]; exact a7 h0 h'
      · rw [Cp]; exact a8 h0 h'
    · have h0 := h 0; rw [Ct'] at h0; rw [T.act'] at hf; rcases mem_insert.1 hf with rfl | hf <;> [skip; obtain rfl := mem_singleton.1 hf]
      · rw [Ce]; exact a9 h0 h'
      · rw [Cp]; exact a10 h0 h'
  -- both enzymes are 0, so the tiers are constant and have both signs
  have cst : ∀ s ∈ ({t, t'} : Finset τ), (∀ i, A.act s i = {e, p}) → hi s ≤ lo s := fun s hs ha => by
    by_contra hc; push Not at hc
    have hN := hn1 s
    have := width s hs ha 0 ((hi s - lo s) / A.n s) (div_pos (by linarith) (by linarith)) (by rw [key.1]; exact ⟨le_rfl, (div_pos (by linarith) (by linarith)).le⟩) (by rw [key.2]; exact ⟨le_rfl, (div_pos (by linarith) (by linarith)).le⟩)
    rw [sub_zero, mul_div_cancel₀ _ (by linarith)] at this; exact lt_irrefl _ this
  have ze : ∀ s ∈ ({t, t'} : Finset τ), ∀ i, ∀ f ∈ A.act s i, z f = 0 := fun s hs i f hf => by
    have : f ∈ ({e, p} : Finset A.Free) := by
      rcases mem_insert.1 hs with rfl | hs'
      · rwa [T.act] at hf
      · obtain rfl := mem_singleton.1 hs'; rwa [T.act'] at hf
    rcases mem_insert.1 this with rfl | h; exacts [key.1, mem_singleton.1 h ▸ key.2]
  have zt : ∀ s ∈ ({t, t'} : Finset τ), lo s ≤ 0 ∧ 0 ≤ hi s := fun s hs => by
    by_contra hc
    refine hC (fun f => ∀ k, f ≠ .inr ⟨s, k⟩) ⟨fun s' hs' k k' h k2 h2 => ?_, fun s' hs' h1 h2 k k2 h => ?_, fun s' hs' i f hf h h' k k2 h2 => ?_, fun s' hs' i f hf h h' k h2 => ?_⟩ (.inr ⟨s, 0⟩) (Or.inl ⟨s, hs, 0, rfl⟩) 0 rfl
    · cases h2; exact h k rfl
    · cases h; exact hc ⟨h1, h2⟩
    · rw [ze s' hs' i f hf] at h'; rcases h' with h' | h' <;> linarith [h'.2.1]
    · subst h2
      rcases mem_insert.1 hs' with r | r <;> [subst r; obtain rfl := mem_singleton.1 r] <;> rcases mem_insert.1 hs with q | q <;> [subst q; obtain rfl := mem_singleton.1 q; subst q; obtain rfl := mem_singleton.1 q]
      all_goals first | rw [T.act] at hf | rw [T.act'] at hf
      all_goals rcases mem_insert.1 hf with r | r <;> [skip; replace r := mem_singleton.1 r]
      all_goals first | exact o1 (by rw [← r]; rfl) | exact o2 (by rw [← r]; rfl) | exact o3 (by rw [← r]; rfl) | exact o4 (by rw [← r]; rfl)
  rintro f (⟨s, hs, k, rfl⟩ | ⟨s, hs, i, he⟩)
  · have a := (hlh s hs).1 k; have b := zt s hs
    have c : hi s ≤ lo s := by
      rcases mem_insert.1 hs with r | r
      · subst r; exact cst _ hs T.act
      · obtain rfl := mem_singleton.1 r; exact cst _ hs T.act'
    exact le_antisymm (by linarith [a.2, b.1]) (by linarith [a.1, b.2])
  · exact ze s hs i f he

theorem twins_wit (W : ℝ) (hW : 0 < W) (t t' : τ) (e p : A.Free) (T : A.Twins t t' e p) (hlt : W < (A.n t : ℝ) + A.n t' - 1) : ∃ T z d, Wit A W T z d := by
  obtain ⟨o1, o2, o3, o4⟩ := T.out
  have hN : ∀ s, (1 : ℝ) ≤ A.n s := fun s => by exact_mod_cast A.hn s
  have h1 := hN t; have h2 := hN t'
  set N := ((A.n t : ℕ) : ℝ) with eN
  set N' := ((A.n t' : ℕ) : ℝ) with eN'
  -- z_e = a, z_p = a - 1; the first tier goes from -c to η, the second from -η to c'
  have hs : 0 < N + N' := by linarith
  have q1 : (W + 1) * (N / (N + N')) < N := by rw [← mul_div_assoc, div_lt_iff₀ hs]; nlinarith
  have q2 : (W + 1) * (N' / (N + N')) < N' := by rw [← mul_div_assoc, div_lt_iff₀ hs]; nlinarith
  have q3 : N / (N + N') + N' / (N + N') = 1 := by field_simp
  have q4 : 0 < N / (N + N') := by positivity
  have q5 : 0 < N' / (N + N') := by positivity
  set a := N / (N + N')
  set b := N' / (N + N')
  have hω : 0 < W + 1 := by linarith
  obtain ⟨c, c1, c2⟩ := exists_between q1
  obtain ⟨c', c1', c2'⟩ := exists_between q2
  have c0 : 0 < c := (mul_pos hω q4).trans c1
  have c0' : 0 < c' := (mul_pos hω q5).trans c1'
  obtain ⟨η, η0, η1⟩ := exists_between (lt_min (sub_pos.2 c2) (sub_pos.2 c2'))
  have η2 := η1.trans_le (min_le_left _ _); have η3 := η1.trans_le (min_le_right _ _)
  let s : Fin 2 → τ := fun j => if j = 0 then t else t'
  have si : Function.Injective s := by
    intro j j'; fin_cases j <;> fin_cases j' <;> simp [s, T.ne, T.ne.symm]
  obtain ⟨z, zs, zx, zo⟩ := lines (A := A) s si (two e p) (two_xi T.laws) (fun j k => by fin_cases k; exacts [two_out o1 o3 j, two_out o2 o4 j])
    (fun j => if j = 0 then a else -b) (fun j => if j = 0 then -c else -η) (fun j => if j = 0 then η else c')
  have ze : z e = a := zx 0
  have zp : z p = -b := (show z p = z (two e p 1) from rfl).trans ((zx 1).trans (by simp))
  have z1 : ∀ k, z (.inr ⟨t, k⟩) = -c + k * ((η + c) / N) := fun k => by have := zs 0 k; simpa [s] using this
  have z2 : ∀ k, z (.inr ⟨t', k⟩) = -η + k * ((c' + η) / N') := fun k => by have := zs 1 k; simpa [s] using this
  have im : ∀ u, u ∈ univ.image s ↔ u = t ∨ u = t' := fun u => by
    simp only [mem_image, mem_univ, true_and, Fin.exists_fin_two, s]; simp [eq_comm]
  have zl : z (.inr ⟨t, 0⟩) = -c ∧ z (.inr ⟨t, Fin.last _⟩) = η ∧ z (.inr ⟨t', 0⟩) = -η ∧ z (.inr ⟨t', Fin.last _⟩) = c' := by
    refine ⟨by rw [z1]; simp, ?_, by rw [z2]; simp, ?_⟩
    · rw [z1, Fin.val_last, ← eN]; field_simp; ring
    · rw [z2, Fin.val_last, ← eN']; field_simp; ring
  obtain ⟨l1, l2, l3, l4⟩ := zl
  refine ⟨univ.image s, z, fun _ _ => False, ⟨⟨t, (im t).2 (Or.inl rfl)⟩, fun u hu i => ?_, fun u hu k k' => zo u (fun j hj => hu (hj ▸ mem_image_of_mem _ (mem_univ j))) k k', fun C hC => ?_⟩⟩
  · right
    refine ⟨e, ?_, p, ?_, ?_⟩
    · rcases (im u).1 hu with rfl | rfl <;> [rw [T.act]; rw [T.act']] <;> simp
    · rcases (im u).1 hu with rfl | rfl <;> [rw [T.act]; rw [T.act']] <;> simp
    · rw [ze, zp, sub_neg_eq_add, q3]
      rcases (im u).1 hu with rfl | rfl
      · rw [z1, z1, show -c + ((i.succ : Fin _) : ℕ) * ((η + c) / N) - (-c + ((i.castSucc : Fin _) : ℕ) * ((η + c) / N)) = (η + c) / N by simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring,
          abs_of_pos (by positivity), div_lt_one (by linarith)]; linarith
      · rw [z2, z2, show -η + ((i.succ : Fin _) : ℕ) * ((c' + η) / N') - (-η + ((i.castSucc : Fin _) : ℕ) * ((c' + η) / N')) = (c' + η) / N' by simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring,
          abs_of_pos (by positivity), div_lt_one (by linarith)]; linarith
  · have L1 : Laws A (univ.image s) (.inr t) := Or.inl ⟨t, (im t).2 (Or.inl rfl), rfl⟩
    have L2 : Laws A (univ.image s) (.inr t') := Or.inl ⟨t', (im t').2 (Or.inr rfl), rfl⟩
    have a1 : ∀ i, e ∈ A.act t i := fun i => by rw [T.act]; simp
    have a2 : ∀ i, p ∈ A.act t' i := fun i => by rw [T.act']; simp
    have C1 : C (.inr t) := hC.m t 0 (Fin.last _) L1 (by rw [l1, l2]; nlinarith)
    have C2 : C (.inr t') := hC.m t' 0 (Fin.last _) L2 (by rw [l3, l4]; nlinarith)
    have C3 : C (A.lw e) := hC.s t ⟨0, A.hn t⟩ 0 e (a1 _) (Or.inl rfl) id L1 (Or.inr ⟨t, (im t).2 (Or.inl rfl), ⟨0, A.hn t⟩, e, a1 _, rfl⟩) C1 (by rw [l1, ze]; nlinarith)
    have C4 : C (A.lw p) := hC.s t' ⟨A.n t' - 1, by have := A.hn t'; omega⟩ (Fin.last _) p (a2 _) (Or.inr (by have := A.hn t'; ext; simp; omega)) id L2
      (Or.inr ⟨t', (im t').2 (Or.inr rfl), ⟨0, A.hn t'⟩, p, a2 _, rfl⟩) C2 (by rw [l4, zp]; nlinarith)
    rintro l (⟨u, hu, rfl⟩ | ⟨u, hu, i, f, hf, rfl⟩) <;> rcases (im u).1 hu with rfl | rfl
    · exact C1
    · exact C2
    · rw [T.act] at hf; rcases mem_insert.1 hf with rfl | hf; exacts [C3, mem_singleton.1 hf ▸ C4]
    · rw [T.act'] at hf; rcases mem_insert.1 hf with rfl | hf; exacts [C3, mem_singleton.1 hf ▸ C4]

/-! ### a run of tiers with one phosphatase -/

theorem run_in {L : ℕ} {s : ℕ → τ} {e p : A.Free} (R : A.SharedRun L s e p) :
    PathIn A (L + 1) (fun t => A.n (s t)) (extS (L + 1) (fun _ => True) (fun _ => False) True) (fun t => s t) (fun j => match j with
      | .inl _ => p
      | .inr (.inl u) => u.2.elim
      | .inr (.inr _) => e) := by
  have mem := mem_shared (L + 1) (fun _ => True) (fun _ => False) True
  refine ⟨fun t t' h => Fin.ext (R.inj t (by omega) t' (by omega) h), fun _ => rfl, fun t i f => ?_, fun j j' h => ?_, fun j t => ?_, fun j => ?_⟩
  · obtain ⟨t, ht⟩ := t
    rcases t with _ | t
    · rw [show A.act (s 0) i = _ from R.first i, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl)
        exacts [Or.inl ⟨.inr (.inr ⟨(), trivial⟩), ((mem 0).2.2 _).2 rfl, rfl⟩, Or.inl ⟨.inl (), (mem 0).1.2 trivial, rfl⟩]
      · rintro (⟨j, _, rfl⟩ | ⟨h, _⟩)
        · rcases j with j | j | j; exacts [Or.inr rfl, j.2.elim, Or.inl rfl]
        · exact absurd h (lt_irrefl _)
    · rw [show A.act (s (t + 1)) i = _ from R.next t (by omega) i, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl)
        exacts [Or.inr ⟨Nat.succ_pos t, rfl⟩, Or.inl ⟨.inl (), (mem _).1.2 trivial, rfl⟩]
      · rintro (⟨j, hj, rfl⟩ | ⟨h, rfl⟩)
        · rcases j with j | j | j
          exacts [Or.inr rfl, j.2.elim, absurd (((mem (t + 1)).2.2 j).1 hj) (Nat.succ_ne_zero t)]
        · exact Or.inl rfl
  · rcases j with j | j | j <;> rcases j' with j' | j' | j'
    exacts [rfl, j'.2.elim, absurd h.symm R.laws, j.2.elim, j.2.elim, j.2.elim, absurd h R.laws, j'.2.elim, congrArg _ (congrArg _ (Subsingleton.elim _ _))]
  · rcases j with j | j | j
    exacts [(R.out t (by omega)).2, j.2.elim, (R.out t (by omega)).1]
  · rcases j with j | j | j
    exacts [⟨0, by omega, (mem 0).1.2 trivial⟩, j.2.elim, ⟨0, by omega, ((mem 0).2.2 _).2 rfl⟩]

theorem run_image (L : ℕ) (s : ℕ → τ) : univ.image (fun t : Fin (L + 1) => s t) = (range (L + 1)).image s := by
  ext u; simp only [mem_image, mem_univ, true_and, mem_range]
  exact ⟨fun ⟨t, h⟩ => ⟨t, t.2, h⟩, fun ⟨t, h, h'⟩ => ⟨⟨t, h⟩, h'⟩⟩

theorem run_cert (W : ℝ) (L : ℕ) (hL : 1 ≤ L) (s : ℕ → τ) (e p : A.Free) (R : A.SharedRun L s e p) (h : W20 (fun t => A.n (s t)) L ≤ W) : A.Cert W ((range (L + 1)).image s) := by
  have hN : ∀ t, (1 : ℝ) ≤ A.n (s t) := fun t => by exact_mod_cast A.hn _
  obtain ⟨_, b⟩ := W20_size (fun t => (A.n (s t) : ℝ)) hN L hL
  rw [← run_image]
  refine path_cert (run_in R) W fun v lo hi c hd hc => shared_test _ _ _ _ _ W (fun _ => A.hn _) L.succ_pos (.inl trivial) (fun t ht => by have := b t (by omega); linarith)
    (fun y e lo hi a F _ mix => nt20 hN L hL h (fun _ _ => trivial) (fun _ _ => id) F mix) v lo hi c ⟨hd, hc⟩

theorem run_wit (W : ℝ) (hW : 0 < W) (L : ℕ) (hL : 1 ≤ L) (s : ℕ → τ) (e p : A.Free) (R : A.SharedRun L s e p) (h : W < W20 (fun t => A.n (s t)) L) : ∃ T z d, Wit A W T z d := by
  have C := cfg20 (fun t => A.n (s t)) (fun _ => A.hn _) 0 L hL (S := fun _ => True) (O := fun _ => False) True (fun _ _ => trivial) (fun _ _ => id) W hW (by simpa only [Nat.zero_add] using h)
  rw [Nat.zero_add] at C
  obtain ⟨v, l, h, d, dU, hw, hF⟩ := shared_lines (L + 1) (fun _ => True) (fun _ => False) True (fun t => A.n (s t)) (fun _ => A.hn _) L.succ_pos ⟨0, L.succ_pos, trivial⟩ (.inl trivial) W hW 0 L (Nat.zero_le _) (Nat.lt_succ_self _) C
  exact ⟨_, path_wit (run_in R) L.succ_pos W v l h d dU hw hF⟩

/-! ### networks that are put together from modules -/

theorem module_cert (W : ℝ) (hW : 0 < W) (T : Finset τ) (h : A.Module W T) : A.Cert W T := by
  cases h with
  | tier t h1 h2 => exact tier_cert W hW t h1 h2
  | twins t t' e p h1 h2 => exact twins_cert W hW t t' e p h1 h2
  | run L s e p h1 h2 h3 => exact run_cert W L h1 s e p h2 h3

/-- a network with a certificate at the threshold of one of its modules -/
theorem exact_of_cert [Fintype τ] [Fintype ε] (W : ℝ) (hW : 0 < W) (h : A.Cert W univ) : A.Safe (1 / W) ∧ (A.Connected → A.Attains W → A.Exact W) := by
  have hs := safe_of_cert W hW h
  refine ⟨hs, fun hA hat => exact_of W hW hs fun V hV hlt => ?_⟩
  have : ∃ T z d, Wit A V T z d := by
    cases hat with
    | tier t e p h1 h2 h3 h4 h5 => exact tier_wit V hV t e p h1 h2 h3 h4 (by rw [h5]; exact hlt)
    | twins t t' e p h1 h2 => exact twins_wit V hV t t' e p h1 (by rw [h2]; exact hlt)
    | run L s e p h1 h2 h3 => exact run_wit V hV L h1 s e p h2 (by rw [h3]; exact hlt)
  obtain ⟨T, z, d, H⟩ := this
  obtain ⟨z', d', a, b, c⟩ := extend hV hA H
  exact ⟨z', d', a, b, c⟩

/-- **the safe loading of a network that is put together from modules** -/
theorem Theorem12_modules [Fintype τ] [Fintype ε] (W : ℝ) (hW : 0 < W) (h : A.Assembled (A.Module W) univ) : A.Safe (1 / W) ∧ (A.Connected → A.Attains W → A.Exact W) :=
  exact_of_cert W hW (assembled_cert (fun T => module_cert W hW T) h)

/-- the enzymes of the n-site cycle -/
theorem act1 (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (t : Fin 1) (i) : (netKP 1 one_pos n hn).act t i = {.inl 0, .inl 1} := by
  ext f
  refine (mem_act t i f).trans ?_
  rw [mem_insert, mem_singleton]
  constructor
  · rintro (⟨e, _, rfl⟩ | ⟨h, _⟩)
    · fin_cases e; exacts [Or.inl rfl, Or.inr rfl]
    · omega
  · rintro (rfl | rfl); exacts [Or.inl ⟨0, by simp [extKP], rfl⟩, Or.inl ⟨1, by simp [extKP], rfl⟩]
end EL.Gen
