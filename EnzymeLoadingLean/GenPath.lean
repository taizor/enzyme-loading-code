/-
  **The criterion on a path of tiers**: T tiers of n t sites, the external enzymes ext t on tier t, and the top form of tier t - 1 on tier t.
  The test is stated with functions on ℕ: v (external enzymes), lo, hi, a (least value, greatest value and value of the top form of a tier).
  `PathIn`: tiers of any network that form such a path.  `path_cert`, `path_wit`: the certificate of these tiers and a witness on them, from
  statements about the numbers.  `path_safe`, `path_unsafe`: the case where the path is the whole network.
-/
import EnzymeLoadingLean.Connect

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

variable {ε : Type} [Fintype ε] [DecidableEq ε]

/-- the numbers of a tangent vector on a path -/
structure PData (T : ℕ) (n : ℕ → ℕ) (ext : ℕ → Finset ε) (v : ε → ℝ) (lo hi a : ℕ → ℝ) : Prop where
  mem : ∀ t < T, lo t ≤ a t ∧ a t ≤ hi t
  width : ∀ t < T, ∀ u w : ℝ, u < w → (∀ e ∈ ext t, u ≤ v e ∧ v e ≤ w) → (0 < t → u ≤ a (t - 1) ∧ a (t - 1) ≤ w) → hi t - lo t < n t * (w - u)

/-- the rules (M), (E), (S) on a path -/
structure PClosed (T : ℕ) (ext : ℕ → Finset ε) (W : ℝ) (v : ε → ℝ) (lo hi a : ℕ → ℝ) (cE : ε → Prop) (cT : ℕ → Prop) : Prop where
  m : ∀ t < T, lo t ≤ 0 → 0 ≤ hi t → cT t
  e : ∀ t < T, ∀ e ∈ ext t, cE e → ((hi t < 0 ∧ 0 < v e ∧ -hi t ≤ v e) ∨ (0 < lo t ∧ v e < 0 ∧ lo t ≤ -v e)) → cT t
  s : ∀ t < T, ∀ e ∈ ext t, cT t → ((0 ≤ v e ∧ lo t ≤ -((W + 1) * v e)) ∨ (v e ≤ 0 ∧ -((W + 1) * v e) ≤ hi t)) → cE e
  eU : ∀ t, t + 1 < T → cT t → ((hi (t + 1) < 0 ∧ 0 < a t ∧ -hi (t + 1) ≤ a t) ∨ (0 < lo (t + 1) ∧ a t < 0 ∧ lo (t + 1) ≤ -a t)) → cT (t + 1)
  sU : ∀ t, t + 1 < T → cT (t + 1) → ((0 ≤ a t ∧ lo (t + 1) ≤ -((W + 1) * a t)) ∨ (a t ≤ 0 ∧ -((W + 1) * a t) ≤ hi (t + 1))) → cT t

/-- the tiers s 0, .., s (T - 1) of a network form a path with the external enzymes x e -/
structure PathIn {τ ε' : Type} [DecidableEq τ] [DecidableEq ε'] (A : Arch τ ε') (T : ℕ) (n : ℕ → ℕ) (ext : ℕ → Finset ε) (s : Fin T → τ) (x : ε → A.Free) : Prop where
  inj : Function.Injective s
  n : ∀ t, A.n (s t) = n t
  act : ∀ t i f, f ∈ A.act (s t) i ↔ (∃ e ∈ ext t, f = x e) ∨ ∃ h : 0 < t.1, f = .inr ⟨s ⟨t.1 - 1, by omega⟩, Fin.last _⟩
  xi : ∀ e e', A.lw (x e) = A.lw (x e') → e = e'
  xs : ∀ e t, A.lw (x e) ≠ .inr (s t)
  ext : ∀ e, ∃ t < T, e ∈ ext t

section
variable {τ ε' : Type} [DecidableEq τ] [DecidableEq ε'] {A : Arch τ ε'} {T : ℕ} {n : ℕ → ℕ} {ext : ℕ → Finset ε} {s : Fin T → τ} {x : ε → A.Free}

omit [Fintype ε] [DecidableEq ε] in
/-- the numbers of a path in a network -/
theorem path_num (P : PathIn A T n ext s x) (W : ℝ) (z : A.Free → ℝ) (lo hi : τ → ℝ)
    (hK : ∀ t ∈ univ.image s, ∀ (i : Fin (A.n t)) (u v : ℝ), u < v → (∀ e ∈ A.act t i, u ≤ z e ∧ z e ≤ v) → |z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩)| < v - u)
    (hlh : ∀ t ∈ univ.image s, (∀ k, lo t ≤ z (.inr ⟨t, k⟩) ∧ z (.inr ⟨t, k⟩) ≤ hi t) ∧ ∃ k k', lo t = z (.inr ⟨t, k⟩) ∧ hi t = z (.inr ⟨t, k'⟩))
    (hC : ∀ C, A.ClosedOn W (univ.image s) lo hi z C → ∀ f, A.On (univ.image s) f → C f)
    (H : ∀ (lo' hi' a' : ℕ → ℝ), (∀ t (h : t < T), lo' t = lo (s ⟨t, h⟩) ∧ hi' t = hi (s ⟨t, h⟩) ∧ a' t = z (.inr ⟨s ⟨t, h⟩, Fin.last _⟩)) → PData T n ext (fun e => z (x e)) lo' hi' a' →
      (∀ cE cT, PClosed T ext W (fun e => z (x e)) lo' hi' a' cE cT → (∀ e, cE e) ∧ ∀ t < T, cT t) → (∀ e, z (x e) = 0) ∧ ∀ t < T, lo' t = 0 ∧ hi' t = 0) :
    ∀ f, A.On (univ.image s) f → z f = 0 := by
  have ms : ∀ t, s t ∈ univ.image s := fun t => mem_image_of_mem _ (mem_univ t)
  let lo' : ℕ → ℝ := fun t => if h : t < T then lo (s ⟨t, h⟩) else 0
  let hi' : ℕ → ℝ := fun t => if h : t < T then hi (s ⟨t, h⟩) else 0
  let a' : ℕ → ℝ := fun t => if h : t < T then z (.inr ⟨s ⟨t, h⟩, Fin.last _⟩) else 0
  have eL : ∀ t (h : t < T), lo' t = lo (s ⟨t, h⟩) := fun t h => dite_eq_left h
  have eH : ∀ t (h : t < T), hi' t = hi (s ⟨t, h⟩) := fun t h => dite_eq_left h
  have eA : ∀ t (h : t < T), a' t = z (.inr ⟨s ⟨t, h⟩, Fin.last _⟩) := fun t h => dite_eq_left h
  have hdat : PData T n ext (fun e => z (x e)) lo' hi' a' := by
    refine ⟨fun t ht => ?_, fun t ht u w huw h1 h2 => ?_⟩
    · rw [eL t ht, eH t ht, eA t ht]; exact (hlh _ (ms _)).1 _
    · rw [eL t ht, eH t ht, ← P.n ⟨t, ht⟩]
      obtain ⟨k, k', e1, e2⟩ := (hlh _ (ms ⟨t, ht⟩)).2
      rw [e1, e2]
      exact tier_lt z (s ⟨t, ht⟩) u w huw (fun i => hK _ (ms _) i u w huw fun e he => by
        rcases (P.act _ _ _).1 he with ⟨e', he', rfl⟩ | ⟨h, rfl⟩
        · exact h1 e' he'
        · have := h2 h; rwa [eA (t - 1) (by omega)] at this) k k'
  -- a law of the path as a law of the network
  have key : ∀ cE cT, PClosed T ext W (fun e => z (x e)) lo' hi' a' cE cT → (∀ e, cE e) ∧ ∀ t < T, cT t := fun cE cT hc => by
    let C : A.Free → Prop := fun f => (∀ e, A.lw f = A.lw (x e) → cE e) ∧ ∀ t : Fin T, A.lw f = .inr (s t) → cT t
    have cx : ∀ e, C (x e) ↔ cE e := fun e => ⟨fun h => h.1 e rfl, fun h => ⟨fun e' h' => P.xi _ _ h' ▸ h, fun t h' => absurd h' (P.xs e t)⟩⟩
    have cs : ∀ t k, C (.inr ⟨s t, k⟩) ↔ cT t := fun t k => ⟨fun h => h.2 t rfl, fun h => ⟨fun e h' => absurd h'.symm (P.xs e t), fun t' h' => by
      have : s t = s t' := by simpa [Arch.lw] using h'
      exact P.inj this ▸ h⟩⟩
    have r := hC C ⟨fun t ht k k' h => ?_, fun t ht h1 h2 k => ?_, fun t ht i e he h h' k => ?_, fun t ht i e he h h' => ?_⟩
    · refine ⟨fun e => ?_, fun t ht => (cs ⟨t, ht⟩ 0).1 (r _ (Or.inl ⟨_, ms _, 0, rfl⟩))⟩
      obtain ⟨t, ht, he⟩ := P.ext e
      exact (cx e).1 (r _ (Or.inr ⟨_, ms ⟨t, ht⟩, ⟨0, A.hn _⟩, (P.act _ _ _).2 (Or.inl ⟨e, he, rfl⟩)⟩))
    all_goals obtain ⟨t, -, rfl⟩ := mem_image.1 ht
    · exact (cs t k').2 ((cs t k).1 h)
    · exact (cs t k).2 (hc.m t t.2 (by rw [eL t t.2]; exact h1) (by rw [eH t t.2]; exact h2))
    · refine (cs t k).2 ?_
      rcases (P.act _ _ _).1 he with ⟨e', he', rfl⟩ | ⟨h0, rfl⟩
      · exact hc.e t t.2 e' he' ((cx e').1 h) (by rw [eL t t.2, eH t t.2]; exact h')
      · have h3 := hc.eU (t - 1) (by omega) ((cs _ _).1 h)
        rw [show t.1 - 1 + 1 = t.1 by omega] at h3
        exact h3 (by rw [eL t t.2, eH t t.2, eA (t - 1) (by omega)]; exact h')
    · have h := (cs t 0).1 (h 0)
      rcases (P.act _ _ _).1 he with ⟨e', he', rfl⟩ | ⟨h0, rfl⟩
      · exact (cx e').2 (hc.s t t.2 e' he' h (by rw [eL t t.2, eH t t.2]; exact h'))
      · have h3 := hc.sU (t - 1) (by omega)
        rw [show t.1 - 1 + 1 = t.1 by omega] at h3
        exact (cs _ _).2 (h3 h (by rw [eL t t.2, eH t t.2, eA (t - 1) (by omega)]; exact h'))
  obtain ⟨r1, r2⟩ := H lo' hi' a' (fun t h => ⟨eL t h, eH t h, eA t h⟩) hdat key
  have zs : ∀ (t : Fin T) k, z (.inr ⟨s t, k⟩) = 0 := fun t k => by
    obtain ⟨p, q⟩ := r2 t t.2
    rw [eL t t.2] at p; rw [eH t t.2] at q
    obtain ⟨p', q'⟩ := (hlh _ (ms t)).1 k
    change lo (s t) = 0 at p; change hi (s t) = 0 at q
    linarith
  rintro f (⟨t, ht, k, rfl⟩ | ⟨t, ht, i, he⟩) <;> obtain ⟨t, -, rfl⟩ := mem_image.1 ht
  · exact zs t k
  · rcases (P.act _ _ _).1 he with ⟨e', he', rfl⟩ | ⟨h0, rfl⟩
    exacts [r1 e', zs _ _]

omit [Fintype ε] [DecidableEq ε] in
/-- **the certificate of a path in a network** -/
theorem path_cert (P : PathIn A T n ext s x) (W : ℝ)
    (H : ∀ (v : ε → ℝ) (lo hi a : ℕ → ℝ), PData T n ext v lo hi a →
      (∀ cE cT, PClosed T ext W v lo hi a cE cT → (∀ e, cE e) ∧ ∀ t < T, cT t) → (∀ e, v e = 0) ∧ ∀ t < T, lo t = 0 ∧ hi t = 0) : A.Cert W (univ.image s) :=
  fun z lo hi hK hlh hC => path_num P W z lo hi hK hlh hC (fun lo' hi' a' _ => H _ lo' hi' a')
end

section
variable {T : ℕ} {n : ℕ → ℕ} {ext : ℕ → Finset ε} {hn : ∀ t, 1 ≤ n t} {h0 : (ext 0).Nonempty} {hext : ∀ e, ∃ t < T, e ∈ ext t}

theorem mem_act (t : Fin T) (i) (f : (path T n ext hn h0 hext).Free) : f ∈ (path T n ext hn h0 hext).act t i ↔
    (∃ e ∈ ext t, f = .inl e) ∨ ∃ h : 0 < t.1, f = .inr ⟨⟨t.1 - 1, by omega⟩, Fin.last _⟩ := mem_pathAct T n ext t f

/-- the path itself -/
theorem path_in : PathIn (path T n ext hn h0 hext) T n ext id Sum.inl :=
  ⟨Function.injective_id, fun _ => rfl, fun t _ f => mem_pathAct T n ext t f, fun e e' h => by simpa [Arch.lw] using h, fun e t h => (by cases h), hext⟩

/-- **safe side on a path** -/
theorem path_safe (W : ℝ) (hW : 0 < W)
    (H : ∀ (v : ε → ℝ) (lo hi a : ℕ → ℝ), PData T n ext v lo hi a →
      (∀ cE cT, PClosed T ext W v lo hi a cE cT → (∀ e, cE e) ∧ ∀ t < T, cT t) → (∀ e, v e = 0) ∧ ∀ t < T, lo t = 0 ∧ hi t = 0) :
    (path T n ext hn h0 hext).Safe (1 / W) := safe_of_cert W hW (by simpa using path_cert path_in W H)
end

/-- the strict rules for forms on a straight line from l t to h t -/
structure PStrict (T : ℕ) (ext : ℕ → Finset ε) (W : ℝ) (v : ε → ℝ) (l h : ℕ → ℝ) (d : ℕ → ε → Prop) (cE : ε → Prop) (cT : ℕ → Prop) : Prop where
  m : ∀ t < T, l t * h t < 0 → cT t
  e : ∀ t < T, ∀ e ∈ ext t, d t e → cE e → ((l t + v e) * h t < 0 ∨ (h t + v e) * l t < 0) → cT t
  s : ∀ t < T, ∀ e ∈ ext t, ¬ d t e → cT t → ((l t + (W + 1) * v e) * v e < 0 ∨ (h t + (W + 1) * v e) * v e < 0) → cE e
  eU : ∀ t, t + 1 < T → cT t → ((l (t + 1) + h t) * h (t + 1) < 0 ∨ (h (t + 1) + h t) * l (t + 1) < 0) → cT (t + 1)

/-- the strict rules with a direction for the top forms: tier t + 1 is explained by tier t if dU (t + 1), otherwise it explains tier t -/
structure PStrictU (T : ℕ) (ext : ℕ → Finset ε) (W : ℝ) (v : ε → ℝ) (l h : ℕ → ℝ) (d : ℕ → ε → Prop) (dU : ℕ → Prop) (cE : ε → Prop) (cT : ℕ → Prop) : Prop where
  m : ∀ t < T, l t * h t < 0 → cT t
  e : ∀ t < T, ∀ e ∈ ext t, d t e → cE e → ((l t + v e) * h t < 0 ∨ (h t + v e) * l t < 0) → cT t
  s : ∀ t < T, ∀ e ∈ ext t, ¬ d t e → cT t → ((l t + (W + 1) * v e) * v e < 0 ∨ (h t + (W + 1) * v e) * v e < 0) → cE e
  eU : ∀ t, t + 1 < T → dU (t + 1) → cT t → ((l (t + 1) + h t) * h (t + 1) < 0 ∨ (h (t + 1) + h t) * l (t + 1) < 0) → cT (t + 1)
  sU : ∀ t, t + 1 < T → ¬ dU (t + 1) → cT (t + 1) → ((l (t + 1) + (W + 1) * h t) * h t < 0 ∨ (h (t + 1) + (W + 1) * h t) * h t < 0) → cT t

section
variable {τ ε' : Type} [Fintype τ] [Fintype ε'] [DecidableEq τ] [DecidableEq ε'] {A : Arch τ ε'} {T : ℕ} {n : ℕ → ℕ} {ext : ℕ → Finset ε} {s : Fin T → τ} {x : ε → A.Free}

omit [Fintype τ] [Fintype ε'] [DecidableEq τ] [DecidableEq ε'] [Fintype ε] [DecidableEq ε] in
open Classical in
/-- values on lines in the tiers s t, the values v on the enzymes x e, constant elsewhere -/
theorem lines (s : Fin T → τ) (hs : Function.Injective s) (x : ε → A.Free) (xi : ∀ e e', A.lw (x e) = A.lw (x e') → e = e') (xs : ∀ e t, A.lw (x e) ≠ .inr (s t)) (v : ε → ℝ) (l h : ℕ → ℝ) :
    ∃ z : A.Free → ℝ, (∀ (t : Fin T) k, z (.inr ⟨s t, k⟩) = l t + k * ((h t - l t) / A.n (s t))) ∧ (∀ e, z (x e) = v e) ∧ ∀ t, (∀ j, s j ≠ t) → ∀ k k', z (.inr ⟨t, k⟩) = z (.inr ⟨t, k'⟩) := by
  let g : (t : τ) → Fin (A.n t + 1) → ℝ := fun t k => if h' : ∃ j, s j = t then l h'.choose + k * ((h h'.choose - l h'.choose) / A.n t) else if h' : ∃ e, A.lw (x e) = .inr t then v h'.choose else 0
  let z : A.Free → ℝ := Sum.elim (fun e => if h' : ∃ e', A.lw (x e') = .inl e then v h'.choose else 0) (fun p => g p.1 p.2)
  have zs : ∀ (t : Fin T) k, z (.inr ⟨s t, k⟩) = l t + k * ((h t - l t) / A.n (s t)) := fun t k => by
    have h' : ∃ j, s j = s t := ⟨t, rfl⟩
    have e : h'.choose = t := hs h'.choose_spec
    show g (s t) k = _
    simp only [g, dite_eq_left h', e]
  have zx : ∀ e, z (x e) = v e := fun e => by
    have u : ∀ (l : ε' ⊕ τ) (h' : ∃ e', A.lw (x e') = l), l = A.lw (x e) → h'.choose = e := fun l h' hl => xi _ _ (h'.choose_spec.trans hl)
    rcases hx : x e with e' | ⟨t, k⟩
    · have h' : ∃ e'', A.lw (x e'') = .inl e' := ⟨e, by rw [hx]; rfl⟩
      show (if h' : ∃ e'', A.lw (x e'') = .inl e' then v h'.choose else 0) = _
      rw [dite_eq_left h', u _ h' (by rw [hx]; rfl)]
    · have h' : ∃ e'', A.lw (x e'') = .inr t := ⟨e, by rw [hx]; rfl⟩
      have h2 : ¬ ∃ j, s j = t := fun ⟨j, hj⟩ => xs e j (by rw [hx, hj]; rfl)
      show g t k = _
      simp only [g, dite_eq_right h2, dite_eq_left h', u _ h' (by rw [hx]; rfl)]
  refine ⟨z, zs, zx, fun t ht k k' => ?_⟩
  have h2 : ¬ ∃ j, s j = t := fun ⟨j, hj⟩ => ht j hj
  show g t k = g t k'
  simp only [g, dite_eq_right h2]

omit [Fintype τ] [Fintype ε'] [Fintype ε] [DecidableEq ε] in
open Classical in
/-- **a witness on a path in a network**: the forms of tier t lie on a line from l t to h t -/
theorem path_wit_full (P : PathIn A T n ext s x) (hT : 0 < T) (W : ℝ) (v : ε → ℝ) (l h : ℕ → ℝ) (d : ℕ → ε → Prop) (dU : ℕ → Prop)
    (hw : ∀ t < T, ∀ u w : ℝ, u < w → (∀ e ∈ ext t, u ≤ v e ∧ v e ≤ w) → (0 < t → u ≤ h (t - 1) ∧ h (t - 1) ≤ w) → |h t - l t| < n t * (w - u))
    (hF : ∀ cE cT, PStrictU T ext W v l h d dU cE cT → (∀ e, cE e) ∧ ∀ t < T, cT t) :
    ∃ z d, Wit A W (univ.image s) z d ∧ (∀ (t : Fin T) k, z (.inr ⟨s t, k⟩) = l t + k * ((h t - l t) / A.n (s t))) ∧ ∀ e, z (x e) = v e := by
  have ms : ∀ t, s t ∈ univ.image s := fun t => mem_image_of_mem _ (mem_univ t)
  have hnR : ∀ t, (0 : ℝ) < A.n t := fun t => by exact_mod_cast A.hn t
  obtain ⟨z, zs, zx, zo⟩ := lines s P.inj x P.xi P.xs v l h
  have z0 : ∀ t : Fin T, z (.inr ⟨s t, 0⟩) = l t := fun t => by rw [zs]; simp
  have zn : ∀ t : Fin T, z (.inr ⟨s t, Fin.last _⟩) = h t := fun t => by
    have := (hnR (s t)).ne'
    rw [zs, Fin.val_last]; field_simp; ring
  -- the first and the last step
  let f0 : ∀ t : τ, Fin (A.n t) := fun t => ⟨0, A.hn t⟩
  let f1 : ∀ t : τ, Fin (A.n t) := fun t => ⟨A.n t - 1, by have := A.hn t; omega⟩
  have k0 : ∀ t, (0 : Fin (A.n t + 1)) = (f0 t).castSucc ∨ (0 : Fin (A.n t + 1)) = (f0 t).succ := fun t => Or.inl rfl
  have k1 : ∀ t, Fin.last (A.n t) = (f1 t).castSucc ∨ Fin.last (A.n t) = (f1 t).succ := fun t => Or.inr (by
    have := A.hn t; ext; simp [f1]; omega)
  refine ⟨z, fun t f => (∃ j e, s j = t ∧ f = x e ∧ d j e) ∨ ∃ j j', s j = t ∧ A.lw f = .inr (s j') ∧ dU j, ⟨⟨s ⟨0, hT⟩, ms _⟩, fun t ht i => ?_, fun t ht k k' => ?_, fun C hC => ?_⟩, zs, zx⟩
  · obtain ⟨t, -, rfl⟩ := mem_image.1 ht
    have e1 : z (.inr ⟨s t, i.succ⟩) - z (.inr ⟨s t, i.castSucc⟩) = (h t - l t) / A.n (s t) := by
      rw [zs, zs]; simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (A.act (s t) i) z (A.hact _ _)
    obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (A.act (s t) i) z (A.hact _ _)
    have wd : ∀ u w : ℝ, u < w → u ≤ z a → z b ≤ w → |h t - l t| < A.n (s t) * (w - u) := fun u w huw h1 h2 => by
      have r : ∀ f ∈ A.act (s t) i, u ≤ z f ∧ z f ≤ w := fun f hf => ⟨h1.trans (hmin f hf), (hmax f hf).trans h2⟩
      rw [P.n t]
      exact hw t t.2 u w huw (fun e he => by have := r (x e) ((P.act _ _ _).2 (Or.inl ⟨e, he, rfl⟩)); rwa [zx] at this) (fun h0 => by
        have := r _ ((P.act t i _).2 (Or.inr ⟨h0, rfl⟩)); rwa [zn] at this)
    rcases (hmin b hb).eq_or_lt with hab | hab
    · left
      have e2 : h t - l t = 0 := by
        by_contra hne
        have p := abs_pos.2 hne
        have hN := hnR (s t)
        have q : 0 < |h t - l t| / (2 * A.n (s t)) := by positivity
        have := wd (z a - |h t - l t| / (2 * A.n (s t))) (z b + |h t - l t| / (2 * A.n (s t))) (by linarith) (by linarith) (by linarith)
        rw [hab, show (A.n (s t) : ℝ) * (z b + |h t - l t| / (2 * A.n (s t)) - (z b - |h t - l t| / (2 * A.n (s t)))) = |h t - l t| by field_simp; ring] at this
        exact lt_irrefl _ this
      rw [e2, zero_div] at e1; linarith
    · right
      refine ⟨b, hb, a, ha, ?_⟩
      rw [e1, abs_div, abs_of_pos (hnR _), div_lt_iff₀ (hnR _), mul_comm]; exact wd _ _ hab le_rfl le_rfl
  · exact zo t (fun j hj => ht (hj ▸ ms j)) k k'
  · have Lt : ∀ t, Laws A (univ.image s) (.inr (s t)) := fun t => Or.inl ⟨_, ms t, rfl⟩
    have dx : ∀ (t : Fin T) e, ((∃ j e', s j = s t ∧ x e = x e' ∧ d j e') ∨ ∃ j j', s j = s t ∧ A.lw (x e) = .inr (s j') ∧ dU j) ↔ d t e := fun t e => by
      constructor
      · rintro (⟨j, e', h1, h2, h3⟩ | ⟨j, j', _, h2, _⟩)
        · rw [P.inj h1, ← P.xi e e' (by rw [h2])] at h3; exact h3
        · exact absurd h2 (P.xs e j')
      · exact fun h => Or.inl ⟨t, e, rfl, rfl, h⟩
    have du : ∀ (t t' : Fin T) k, ((∃ j e', s j = s t ∧ (.inr ⟨s t', k⟩ : A.Free) = x e' ∧ d j e') ∨ ∃ j j', s j = s t ∧ A.lw (.inr ⟨s t', k⟩) = .inr (s j') ∧ dU j) ↔ dU t := fun t t' k => by
      constructor
      · rintro (⟨j, e', _, h2, _⟩ | ⟨j, j', h1, _, h3⟩)
        · exact absurd (by rw [← h2]; rfl) (P.xs e' t')
        · rwa [P.inj h1] at h3
      · exact fun h => Or.inr ⟨t, t', rfl, rfl, h⟩
    have r := hF (fun e => C (A.lw (x e))) (fun t => ∀ ht : t < T, C (.inr (s ⟨t, ht⟩))) ⟨fun t ht h1 _ => ?_, fun t ht e he hd h1 h2 _ => ?_, fun t ht e he hd h1 h2 => ?_, fun t ht hd h1 h2 _ => ?_, fun t ht hd h1 h2 _ => ?_⟩
    · rintro l' (⟨t, ht, rfl⟩ | ⟨t, ht, i, f, hf, rfl⟩) <;> obtain ⟨t, -, rfl⟩ := mem_image.1 ht
      · exact r.2 t t.2 t.2
      · rcases (P.act _ _ _).1 hf with ⟨e, _, rfl⟩ | ⟨_, rfl⟩
        exacts [r.1 e, r.2 _ (by omega) _]
    · exact hC.m (s ⟨t, ht⟩) 0 (Fin.last _) (Lt _) (by rw [z0, zn]; exact h1)
    · have hm : ∀ i, x e ∈ A.act (s ⟨t, ht⟩) i := fun i => (P.act _ _ _).2 (Or.inl ⟨e, he, rfl⟩)
      have hL : Laws A (univ.image s) (A.lw (x e)) := Or.inr ⟨_, ms ⟨t, ht⟩, f0 _, _, hm _, rfl⟩
      rcases h2 with h2 | h2
      · exact hC.e _ (f0 _) 0 (Fin.last _) _ (hm _) (k0 _) ((dx ⟨t, ht⟩ e).2 hd) (Lt _) hL h1 (by rw [z0, zn, zx]; exact h2)
      · exact hC.e _ (f1 _) (Fin.last _) 0 _ (hm _) (k1 _) ((dx ⟨t, ht⟩ e).2 hd) (Lt _) hL h1 (by rw [z0, zn, zx]; exact h2)
    · have hm : ∀ i, x e ∈ A.act (s ⟨t, ht⟩) i := fun i => (P.act _ _ _).2 (Or.inl ⟨e, he, rfl⟩)
      have hL : Laws A (univ.image s) (A.lw (x e)) := Or.inr ⟨_, ms ⟨t, ht⟩, f0 _, _, hm _, rfl⟩
      rcases h2 with h2 | h2
      · exact hC.s _ (f0 _) 0 _ (hm _) (k0 _) (fun hh => hd ((dx ⟨t, ht⟩ e).1 hh)) (Lt _) hL (h1 ht) (by rw [z0, zx]; exact h2)
      · exact hC.s _ (f1 _) (Fin.last _) _ (hm _) (k1 _) (fun hh => hd ((dx ⟨t, ht⟩ e).1 hh)) (Lt _) hL (h1 ht) (by rw [zn, zx]; exact h2)
    · let t' : Fin T := ⟨t, by omega⟩
      have hm : ∀ i, (.inr ⟨s t', Fin.last _⟩ : A.Free) ∈ A.act (s ⟨t + 1, ht⟩) i := fun i => (P.act ⟨t + 1, ht⟩ _ _).2 (Or.inr ⟨Nat.succ_pos t, rfl⟩)
      rcases h2 with h2 | h2
      · exact hC.e _ (f0 _) 0 (Fin.last _) _ (hm _) (k0 _) ((du ⟨t + 1, ht⟩ t' _).2 hd) (Lt _) (Lt t') (h1 _) (by rw [z0, zn, zn]; exact h2)
      · exact hC.e _ (f1 _) (Fin.last _) 0 _ (hm _) (k1 _) ((du ⟨t + 1, ht⟩ t' _).2 hd) (Lt _) (Lt t') (h1 _) (by rw [z0, zn, zn]; exact h2)
    · let t' : Fin T := ⟨t, by omega⟩
      have hm : ∀ i, (.inr ⟨s t', Fin.last _⟩ : A.Free) ∈ A.act (s ⟨t + 1, ht⟩) i := fun i => (P.act ⟨t + 1, ht⟩ _ _).2 (Or.inr ⟨Nat.succ_pos t, rfl⟩)
      rcases h2 with h2 | h2
      · exact hC.s _ (f0 _) 0 _ (hm _) (k0 _) (fun hh => hd ((du ⟨t + 1, ht⟩ t' _).1 hh)) (Lt _) (Lt t') (h1 ht) (by rw [z0, zn]; exact h2)
      · exact hC.s _ (f1 _) (Fin.last _) _ (hm _) (k1 _) (fun hh => hd ((du ⟨t + 1, ht⟩ t' _).1 hh)) (Lt _) (Lt t') (h1 ht) (by rw [zn, zn]; exact h2)

omit [Fintype τ] [Fintype ε'] [Fintype ε] [DecidableEq ε] in
theorem path_wit (P : PathIn A T n ext s x) (hT : 0 < T) (W : ℝ) (v : ε → ℝ) (l h : ℕ → ℝ) (d : ℕ → ε → Prop) (dU : ℕ → Prop)
    (hw : ∀ t < T, ∀ u w : ℝ, u < w → (∀ e ∈ ext t, u ≤ v e ∧ v e ≤ w) → (0 < t → u ≤ h (t - 1) ∧ h (t - 1) ≤ w) → |h t - l t| < n t * (w - u))
    (hF : ∀ cE cT, PStrictU T ext W v l h d dU cE cT → (∀ e, cE e) ∧ ∀ t < T, cT t) : ∃ z d, Wit A W (univ.image s) z d := by
  obtain ⟨z, d, H, _⟩ := path_wit_full P hT W v l h d dU hw hF; exact ⟨z, d, H⟩
end

section
variable {T : ℕ} {n : ℕ → ℕ} {ext : ℕ → Finset ε} {hn : ∀ t, 1 ≤ n t} {h0 : (ext 0).Nonempty} {hext : ∀ e, ∃ t < T, e ∈ ext t}

/-- **unsafe side on a path**: the input of `exact_of` -/
theorem path_unsafeU (hT : 0 < T) (W : ℝ) (v : ε → ℝ) (l h : ℕ → ℝ) (d : ℕ → ε → Prop) (dU : ℕ → Prop)
    (hw : ∀ t < T, ∀ u w : ℝ, u < w → (∀ e ∈ ext t, u ≤ v e ∧ v e ≤ w) → (0 < t → u ≤ h (t - 1) ∧ h (t - 1) ≤ w) → |h t - l t| < n t * (w - u))
    (hF : ∀ cE cT, PStrictU T ext W v l h d dU cE cT → (∀ e, cE e) ∧ ∀ t < T, cT t) :
    ∃ (z : (path T n ext hn h0 hext).Free → ℝ) (d : Fin T → (path T n ext hn h0 hext).Free → Prop),
      (path T n ext hn h0 hext).Kin z ∧ (∀ l, (path T n ext hn h0 hext).Forced W z d l) ∧ ∃ f, z f ≠ 0 := by
  obtain ⟨z, d', H⟩ := path_wit (path_in (hn := hn) (h0 := h0) (hext := hext)) hT W v l h d dU hw hF
  exact ⟨z, d', H.whole (fun t => mem_image.2 ⟨t, mem_univ _, rfl⟩)⟩

/-- the same with all tiers explained downwards -/
theorem path_unsafe (hT : 0 < T) (W : ℝ) (v : ε → ℝ) (l h : ℕ → ℝ) (d : ℕ → ε → Prop)
    (hw : ∀ t < T, ∀ u w : ℝ, u < w → (∀ e ∈ ext t, u ≤ v e ∧ v e ≤ w) → (0 < t → u ≤ h (t - 1) ∧ h (t - 1) ≤ w) → |h t - l t| < n t * (w - u))
    (hF : ∀ cE cT, PStrict T ext W v l h d cE cT → (∀ e, cE e) ∧ ∀ t < T, cT t) :
    ∃ (z : (path T n ext hn h0 hext).Free → ℝ) (d : Fin T → (path T n ext hn h0 hext).Free → Prop),
      (path T n ext hn h0 hext).Kin z ∧ (∀ l, (path T n ext hn h0 hext).Forced W z d l) ∧ ∃ f, z f ≠ 0 :=
  path_unsafeU hT W v l h d (fun _ => True) hw (fun cE cT C => hF cE cT ⟨C.m, C.e, C.s, fun t ht => C.eU t ht trivial⟩)
end
end EL.Gen
