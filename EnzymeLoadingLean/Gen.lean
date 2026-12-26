/-
  **A general criterion, safe side.**  `Arch`: finitely many tiers (chains of n t ≥ 1 reversible enzymatic steps) and external
  enzymes; on every step of a tier an arbitrary nonempty set of enzymes acts, each an external enzyme or a form of any tier.  Cascades,
  forests, shared enzymes and feedback loops are all of this kind.

  `safe_of`: if for some W > 0 no nonzero z passes the test "every closed set of laws is everything", then every positive steady state
  with all loadings ≤ 1/W has the stable sign.  The network is gone from the test: z is a function on the free species, `Kin` bounds
  the steps of the tiers, `Closed` contains the three rules (M), (E), (S).
-/
import EnzymeLoadingLean.SignReduction

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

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

variable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε]

section
variable (A : Arch τ ε)

def Arch.rev (r : A.Re) : A.Re := (r.1, ![1, 0, 3, 2] r.2)
theorem Arch.rev_rev (r : A.Re) : A.rev (A.rev r) = r := by obtain ⟨c, j⟩ := r; fin_cases j <;> rfl
theorem Arch.lhs_rev (r : A.Re) : A.net.reactant (A.rev r) = A.net.product r := by obtain ⟨c, j⟩ := r; fin_cases j <;> rfl

theorem sum_count (ψ : A.Sp → ℝ) (l : List A.Sp) : ∑ s, ψ s * (l.count s : ℝ) = (l.map ψ).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    have : ∑ s, ψ s * (((if (a == s) = true then 1 else 0 : ℕ)) : ℝ) = ψ a := by
      rw [Finset.sum_congr rfl (g := fun s => if a = s then ψ s else 0) (fun s _ => by
        by_cases h : a = s
        · subst h; simp
        · simp [h])]
      simp
    rw [this]; ring

/-- a test function against a combination of reactions -/
theorem test_sum (ψ : A.Sp → ℝ) (g : A.Re → ℝ) :
    ∑ s, ψ s * ∑ r, A.net.stoich s r * g r =
      ∑ c : A.Cpx, ((g (c, 0) - g (c, 1)) * (ψ (.inr c) - ψ (.inl (A.enz c)) - ψ (.inl (A.low c))) + (g (c, 2) - g (c, 3)) * (ψ (.inl (A.enz c)) + ψ (.inl (A.high c)) - ψ (.inr c))) := by
  have test : ∀ r, ∑ s, ψ s * A.net.stoich s r = ((A.rhs r).map ψ).sum - ((A.lhs r).map ψ).sum := fun r => by
    rw [← sum_count, ← sum_count, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun s _ => by simp [RNetwork.stoich, Arch.net]; ring)
  have : ∑ s, ψ s * ∑ r, A.net.stoich s r * g r = ∑ r, g r * ∑ s, ψ s * A.net.stoich s r := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [this, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp only [Fin.sum_univ_four, test]
  simp [Arch.lhs, Arch.rhs]; ring

theorem bal_cpx (g : A.Re → ℝ) (hg : ∀ s, ∑ r, A.net.stoich s r * g r = 0) (c : A.Cpx) : g (c, 0) - g (c, 1) = g (c, 2) - g (c, 3) := by
  have h := test_sum A (fun s => if s = .inr c then 1 else 0) g
  simp only [hg, mul_zero, Finset.sum_const_zero] at h
  rw [Finset.sum_eq_single c (fun c' _ hc => by simp [hc]) (fun h => absurd (mem_univ _) h)] at h
  simp at h; linarith

/-- **the balance of a step of a tier** -/
theorem bal_rung (g : A.Re → ℝ) (hg : ∀ s, ∑ r, A.net.stoich s r * g r = 0) (t : τ) (i : Fin (A.n t)) :
    ∑ e : A.act t i, (g (⟨t, i, e⟩, 0) - g (⟨t, i, e⟩, 1)) = 0 := by
  let ψ : A.Sp → ℝ := fun s => match s with
    | .inl (.inr ⟨t', k⟩) => if t' = t ∧ k.1 ≤ i.1 then 1 else 0
    | _ => 0
  have h := test_sum A ψ g
  simp only [hg, mul_zero, Finset.sum_const_zero] at h
  have e : ∀ c : A.Cpx, (g (c, 0) - g (c, 1)) * (ψ (.inr c) - ψ (.inl (A.enz c)) - ψ (.inl (A.low c))) + (g (c, 2) - g (c, 3)) * (ψ (.inl (A.enz c)) + ψ (.inl (A.high c)) - ψ (.inr c)) =
      (g (c, 0) - g (c, 1)) * (ψ (.inl (A.high c)) - ψ (.inl (A.low c))) := fun c => by rw [← bal_cpx A g hg c]; ring
  rw [Finset.sum_congr rfl (fun c _ => e c), Fintype.sum_sigma, Finset.sum_eq_single t, Fintype.sum_sigma, Finset.sum_eq_single i] at h
  · have h1 : ∀ e : A.act t i, ψ (.inl (A.high ⟨t, i, e⟩)) - ψ (.inl (A.low ⟨t, i, e⟩)) = -1 := fun e => by simp [ψ, Arch.high, Arch.low]
    simp only [h1, mul_neg, mul_one, Finset.sum_neg_distrib] at h; linarith
  · intro j _ hj
    refine Finset.sum_eq_zero (fun e _ => ?_)
    have : ψ (.inl (A.high ⟨t, j, e⟩)) = ψ (.inl (A.low ⟨t, j, e⟩)) := by
      have hj' : j.1 ≠ i.1 := fun h => hj (Fin.ext h)
      simp only [ψ, Arch.high, Arch.low, Fin.val_succ, Fin.val_castSucc, true_and]
      exact if_congr (by omega) rfl rfl
    rw [this]; ring
  · intro h; exact absurd (mem_univ _) h
  · intro t' _ ht'
    refine Finset.sum_eq_zero (fun e _ => ?_)
    simp [ψ, Arch.high, Arch.low, ht']
  · intro h; exact absurd (mem_univ _) h

/-! ### the laws -/

/-- the conservation laws with the coefficients y -/
def Arch.psi (y : ε ⊕ τ → ℝ) : A.Sp → ℝ
  | .inl f => y (A.lw f)
  | .inr c => y (A.lw (A.enz c)) + y (.inr c.1)

theorem law (y : ε ⊕ τ → ℝ) (u : A.Sp → ℝ) (g : A.Re → ℝ) (hu : ∀ s, u s = ∑ r, A.net.stoich s r * g r) : ∑ s, A.psi y s * u s = 0 := by
  simp only [hu, test_sum]
  exact Finset.sum_eq_zero (fun c _ => by simp [Arch.psi, Arch.lw, Arch.low, Arch.high])

/-! ### the test -/

/-- **the kinematic condition**: a step of a tier is smaller than the spread of its enzymes -/
def Arch.Kin (z : A.Free → ℝ) : Prop := ∀ t (i : Fin (A.n t)) (u v : ℝ), u < v → (∀ e ∈ A.act t i, u ≤ z e ∧ z e ≤ v) → |z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩)| < v - u

omit [Fintype τ] [Fintype ε] in
/-- two forms of a tier differ by less than n times a bound for the steps -/
theorem tier_lt {A : Arch τ ε} (z : A.Free → ℝ) (t : τ) (u w : ℝ) (huw : u < w) (h : ∀ i : Fin (A.n t), |z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩)| < w - u) (k k' : Fin (A.n t + 1)) :
    z (.inr ⟨t, k'⟩) - z (.inr ⟨t, k⟩) < A.n t * (w - u) := by
  let Z : ℕ → ℝ := fun j => if h : j < A.n t + 1 then z (.inr ⟨t, ⟨j, h⟩⟩) else 0
  have eZ : ∀ j : Fin (A.n t + 1), Z j = z (.inr ⟨t, j⟩) := fun j => dite_eq_left j.2
  have := path_lt Z (A.n t) (A.hn t) (w - u) (by linarith) (fun i hi => by
    have h3 := h ⟨i, hi⟩
    have e3 := eZ (Fin.succ ⟨i, hi⟩); have e4 := eZ (Fin.castSucc ⟨i, hi⟩)
    simp only [Fin.val_succ, Fin.val_castSucc] at e3 e4
    rw [e3, e4]; exact h3) k k' (by have := k.2; omega) (by have := k'.2; omega)
  rwa [eZ, eZ] at this

/-- the rules (M), (E), (S) for a set of laws C; lo, hi: the extremes of the tiers -/
structure Arch.Closed (W : ℝ) (lo hi : τ → ℝ) (z : A.Free → ℝ) (C : ε ⊕ τ → Prop) : Prop where
  m : ∀ t, lo t ≤ 0 → 0 ≤ hi t → C (.inr t)
  e : ∀ t i, ∀ e ∈ A.act t i, C (A.lw e) → ((hi t < 0 ∧ 0 < z e ∧ -hi t ≤ z e) ∨ (0 < lo t ∧ z e < 0 ∧ lo t ≤ -z e)) → C (.inr t)
  s : ∀ t i, ∀ e ∈ A.act t i, C (.inr t) → ((0 ≤ z e ∧ lo t ≤ -((W + 1) * z e)) ∨ (z e ≤ 0 ∧ -((W + 1) * z e) ≤ hi t)) → C (A.lw e)

/-- the same with the rule (S) for each complex: q c is the value of the substrate part of the complex c -/
structure Arch.ClosedC (W : ℝ) (lo hi : τ → ℝ) (z : A.Free → ℝ) (q : A.Cpx → ℝ) (C : ε ⊕ τ → Prop) : Prop where
  m : ∀ t, lo t ≤ 0 → 0 ≤ hi t → C (.inr t)
  e : ∀ t i, ∀ e ∈ A.act t i, C (A.lw e) → ((hi t < 0 ∧ 0 < z e ∧ -hi t ≤ z e) ∨ (0 < lo t ∧ z e < 0 ∧ lo t ≤ -z e)) → C (.inr t)
  s : ∀ c, C (.inr c.1) → ((0 ≤ z (A.enz c) ∧ q c ≤ -((W + 1) * z (A.enz c))) ∨ (z (A.enz c) ≤ 0 ∧ -((W + 1) * z (A.enz c)) ≤ q c)) → C (A.lw (A.enz c))

theorem packet_pos (W lo hi s zE yE yt : ℝ) (cE cT : Prop) (hW : 0 < W) (h1 : lo ≤ s) (h2 : s ≤ hi)
    (hE : (cE ∧ yE = 0) ∨ (¬ cE ∧ ((0 < zE ∧ yE = 1) ∨ (zE < 0 ∧ yE = -1) ∨ (zE = 0 ∧ yE = 0))))
    (ht : (cT ∧ yt = 0) ∨ (¬ cT ∧ ((0 < lo ∧ yt = 1) ∨ (hi < 0 ∧ yt = -1))))
    (rE : cE → ((hi < 0 ∧ 0 < zE ∧ -hi ≤ zE) ∨ (0 < lo ∧ zE < 0 ∧ lo ≤ -zE)) → cT)
    (rS : cT → ((0 ≤ zE ∧ s ≤ -((W + 1) * zE)) ∨ (zE ≤ 0 ∧ -((W + 1) * zE) ≤ s)) → cE) (hn : ¬ (cE ∧ cT)) :
    0 < (yE + yt) * (s + zE) + W * (yE * zE) := by
  rcases hE with ⟨a, rfl⟩ | ⟨a, ⟨a1, rfl⟩ | ⟨a1, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rcases ht with ⟨b, rfl⟩ | ⟨b, ⟨b1, rfl⟩ | ⟨b1, rfl⟩⟩
  · exact absurd ⟨a, b⟩ hn
  · by_contra h; exact b (rE a (Or.inr ⟨b1, by linarith, by linarith⟩))
  · by_contra h; exact b (rE a (Or.inl ⟨b1, by linarith, by linarith⟩))
  · by_contra h; exact a (rS b (Or.inl ⟨a1.le, by linarith⟩))
  · nlinarith [mul_pos hW a1]
  · nlinarith [mul_pos hW a1]
  · by_contra h; exact a (rS b (Or.inr ⟨a1.le, by linarith⟩))
  · nlinarith [mul_pos hW (neg_pos.2 a1)]
  · nlinarith [mul_pos hW (neg_pos.2 a1)]
  · exfalso; rcases le_total 0 s with h | h
    · exact a (rS b (Or.inr ⟨le_rfl, by linarith⟩))
    · exact a (rS b (Or.inl ⟨le_rfl, by linarith⟩))
  · linarith
  · linarith

variable {A}

/-- **the propagation theorem**: x z satisfies all laws and every enzyme is loaded at most 1/W: a closed set of laws is everything -/
theorem propagate (W : ℝ) (hW : 0 < W) (x : A.Sp → ℝ) (hx : ∀ s, 0 < x s) (z : A.Free → ℝ) (qC : A.Cpx → ℝ) (lo hi : τ → ℝ)
    (hlo : ∀ t k, lo t ≤ z (.inr ⟨t, k⟩) ∧ z (.inr ⟨t, k⟩) ≤ hi t)
    (hcpx : ∀ c, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ qC c = (1 - θ) * z (A.low c) + θ * z (A.high c))
    (hl : ∀ f, z f = 0 ∨ W * ∑ c with A.enz c = f, x (.inr c) ≤ x (.inl f)) (C : ε ⊕ τ → Prop)
    (hlaw : ∀ y, (∀ l, C l → y l = 0) → ∑ s, A.psi y s * (x s * Sum.elim z (fun c => qC c + z (A.enz c)) s) = 0) (H : A.ClosedC W lo hi z qC C) : ∀ l, C l := by
  let y : ε ⊕ τ → ℝ := Sum.elim (fun e => yS (C (.inl e)) (z (.inl e))) (fun t => yS (C (.inr t)) (z (.inr ⟨t, 0⟩)))
  have hty : ∀ t, (C (.inr t) ∧ y (.inr t) = 0) ∨ (¬ C (.inr t) ∧ ((0 < lo t ∧ y (.inr t) = 1) ∨ (hi t < 0 ∧ y (.inr t) = -1))) := by
    intro t
    rcases yS_spec (C (.inr t)) (z (.inr ⟨t, 0⟩)) with h | ⟨h, h'⟩
    · exact Or.inl h
    · right; refine ⟨h, ?_⟩
      obtain ⟨a, b⟩ := hlo t 0
      have hm := fun p q => h (H.m t p q)
      rcases h' with ⟨p, e⟩ | ⟨p, e⟩ | ⟨p, e⟩
      · left; refine ⟨?_, e⟩; by_contra q; exact hm (by linarith) (by linarith)
      · right; refine ⟨?_, e⟩; by_contra q; exact hm (by linarith) (by linarith)
      · exact absurd (hm (by linarith) (by linarith)) id
  have hfy : ∀ f : A.Free, (C (A.lw f) ∧ y (A.lw f) = 0) ∨ (¬ C (A.lw f) ∧ ((0 < z f ∧ y (A.lw f) = 1) ∨ (z f < 0 ∧ y (A.lw f) = -1) ∨ (z f = 0 ∧ y (A.lw f) = 0))) := by
    rintro (e | ⟨t, k⟩)
    · exact yS_spec _ _
    · obtain ⟨a, b⟩ := hlo t k
      rcases hty t with h | ⟨h, ⟨p, e⟩ | ⟨p, e⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, Or.inl ⟨by linarith, e⟩⟩
      · exact Or.inr ⟨h, Or.inr (Or.inl ⟨by linarith, e⟩)⟩
  have hf0 : ∀ f, 0 ≤ y (A.lw f) * z f := fun f => by
    rcases hfy f with ⟨_, e⟩ | ⟨_, ⟨p, e⟩ | ⟨p, e⟩ | ⟨p, e⟩⟩ <;> rw [e] <;> linarith
  let q : A.Cpx → ℝ := fun c => (y (A.lw (A.enz c)) + y (.inr c.1)) * (qC c + z (A.enz c)) + W * (y (A.lw (A.enz c)) * z (A.enz c))
  have hq : ∀ c : A.Cpx, ¬ (C (A.lw (A.enz c)) ∧ C (.inr c.1)) → 0 < q c := by
    intro c hc
    obtain ⟨θ, a, b, e⟩ := hcpx c
    obtain ⟨p1, p2⟩ := hlo c.1 c.2.1.castSucc
    obtain ⟨q1, q2⟩ := hlo c.1 c.2.1.succ
    have b' : 0 ≤ 1 - θ := by linarith
    have hs1 : lo c.1 ≤ (1 - θ) * z (A.low c) + θ * z (A.high c) := by
      have := mul_le_mul_of_nonneg_left p1 b'; have := mul_le_mul_of_nonneg_left q1 a; unfold Arch.low Arch.high; linarith
    have hs2 : (1 - θ) * z (A.low c) + θ * z (A.high c) ≤ hi c.1 := by
      have := mul_le_mul_of_nonneg_left p2 b'; have := mul_le_mul_of_nonneg_left q2 a; unfold Arch.low Arch.high; linarith
    rw [← e] at hs1 hs2
    exact packet_pos W (lo c.1) (hi c.1) _ (z (A.enz c)) _ (y (.inr c.1)) _ (C (.inr c.1)) hW hs1 hs2 (hfy (A.enz c)) (hty c.1)
      (H.e c.1 _ _ c.2.2.2) (H.s c) hc
  have hq0 : ∀ c, 0 ≤ q c := fun c => by
    by_cases hc : C (A.lw (A.enz c)) ∧ C (.inr c.1)
    · have e1 : y (A.lw (A.enz c)) = 0 := by rcases hfy (A.enz c) with h | h; exacts [h.2, absurd hc.1 h.1]
      have e2 : y (.inr c.1) = 0 := by rcases hty c.1 with h | h; exacts [h.2, absurd hc.2 h.1]
      simp [q, e1, e2]
    · exact (hq c hc).le
  have hsum : ∑ c, x (.inr c) * q c ≤ 0 := by
    have h := hlaw y (fun l hl => by
      rcases l with e | t
      · rcases hfy (.inl e) with h | h; exacts [h.2, absurd hl h.1]
      · rcases hty t with h | h; exacts [h.2, absurd hl h.1])
    rw [Fintype.sum_sum_type] at h
    have h1 : ∑ c, x (.inr c) * (W * (y (A.lw (A.enz c)) * z (A.enz c))) ≤ ∑ f, A.psi y (.inl f) * (x (.inl f) * z f) := by
      rw [← Finset.sum_fiberwise univ A.enz]
      refine Finset.sum_le_sum (fun f _ => ?_)
      rcases hl f with h0 | hl
      · refine le_of_eq ?_
        rw [h0, mul_zero, mul_zero]
        exact Finset.sum_eq_zero (fun c hc => by rw [(mem_filter.1 hc).2, h0, mul_zero, mul_zero, mul_zero])
      have h2 := mul_le_mul_of_nonneg_left hl (hf0 f)
      calc _ = ∑ c with A.enz c = f, x (.inr c) * (W * (y (A.lw f) * z f)) := Finset.sum_congr rfl (fun c hc => by rw [(mem_filter.1 hc).2])
        _ = y (A.lw f) * z f * (W * ∑ c with A.enz c = f, x (.inr c)) := by rw [← Finset.sum_mul]; ring
        _ ≤ _ := h2.trans (le_of_eq (by simp only [Arch.psi]; ring))
    have h3 : ∑ c, x (.inr c) * q c = ∑ c, A.psi y (.inr c) * (x (.inr c) * (qC c + z (A.enz c))) + ∑ c, x (.inr c) * (W * (y (A.lw (A.enz c)) * z (A.enz c))) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun c _ => by simp only [q, Arch.psi]; ring)
    rw [h3]; simp only [Sum.elim_inl, Sum.elim_inr] at h; linarith
  have hall : ∀ c : A.Cpx, C (A.lw (A.enz c)) ∧ C (.inr c.1) := fun c => by
    by_contra hc
    have h1 := Finset.single_le_sum (f := fun c => x (.inr c) * q c) (fun c _ => mul_nonneg (hx _).le (hq0 c)) (mem_univ c)
    have h2 := mul_pos (hx (.inr c)) (hq c hc)
    linarith
  rintro (e | t)
  · obtain ⟨t, i, ht⟩ := A.hext e
    exact (hall ⟨t, i, ⟨_, ht⟩⟩).1
  · obtain ⟨e, he⟩ := A.hact t ⟨0, A.hn t⟩
    exact (hall ⟨t, ⟨0, A.hn t⟩, ⟨e, he⟩⟩).2

/-- the width of a step, any number of enzymes -/
theorem step_lt {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (φ β E : ι → ℝ) (u v z z' : ℝ) (h1 : ∀ e ∈ I, 0 < φ e) (h2 : ∀ e ∈ I, 0 < β e) (huv : u < v)
    (hE : ∀ e ∈ I, u ≤ E e ∧ E e ≤ v) (hs : ∑ e ∈ I, (φ e - β e) = 0) (hz : ∑ e ∈ I, ((φ e - β e) * E e + φ e * z - β e * z') = 0) : |z' - z| < v - u := by
  have hD : 0 < ∑ e ∈ I, φ e := Finset.sum_pos h1 hI
  have hb : ∑ e ∈ I, β e = ∑ e ∈ I, φ e := by rw [Finset.sum_sub_distrib] at hs; linarith
  have e : (∑ e ∈ I, φ e) * (z' - z) = ∑ e ∈ I, (φ e - β e) * (E e - u) := by
    have e1 : ∑ e ∈ I, (φ e - β e) * (E e - u) = ∑ e ∈ I, (φ e - β e) * E e - (∑ e ∈ I, (φ e - β e)) * u := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hb] at hz
    rw [e1, hs]; linarith
  have key : ∀ e ∈ I, (φ e - β e) * (E e - u) < φ e * (v - u) ∧ -(β e * (v - u)) < (φ e - β e) * (E e - u) := fun e he => by
    obtain ⟨a, b⟩ := hE e he
    have p := h1 e he; have q := h2 e he
    have huv' : 0 < v - u := by linarith
    rcases eq_or_lt_of_le a with h | h
    · rw [← h]; constructor <;> nlinarith [mul_pos p huv', mul_pos q huv']
    · constructor <;> nlinarith [mul_nonneg p.le (by linarith : 0 ≤ v - E e), mul_pos q (by linarith : 0 < E e - u), mul_nonneg q.le (by linarith : 0 ≤ v - E e), mul_pos p (by linarith : 0 < E e - u)]
  have k1 := Finset.sum_lt_sum_of_nonempty hI (fun e he => (key e he).1)
  have k2 := Finset.sum_lt_sum_of_nonempty hI (fun e he => (key e he).2)
  rw [← Finset.sum_mul] at k1; rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hb] at k2
  rw [abs_lt]; constructor
  · refine lt_of_mul_lt_mul_left (a := ∑ e ∈ I, φ e) ?_ hD.le
    rw [e]; linarith
  · refine lt_of_mul_lt_mul_left (a := ∑ e ∈ I, φ e) ?_ hD.le
    rw [e]; exact k1

/-- a route with one-way fluxes f1, b1 (binding of the low form) and f2, b2 (release of the high form) -/
theorem route_step (f1 b1 f2 b2 E z z' C : ℝ) (h1 : 0 < f1) (h2 : 0 < b1) (h3 : 0 < f2) (h4 : 0 < b2) (hs : f1 - b1 = f2 - b2)
    (hC : f1 * (E + z) - b1 * C = f2 * C - b2 * (E + z')) :
    f1 - b1 = f1 * f2 / (b1 + f2) - b1 * b2 / (b1 + f2) ∧
      f1 * (E + z) - b1 * C = (f1 * f2 / (b1 + f2) - b1 * b2 / (b1 + f2)) * E + f1 * f2 / (b1 + f2) * z - b1 * b2 / (b1 + f2) * z' ∧
      0 < b2 / (b1 + f2) ∧ b2 / (b1 + f2) < 1 ∧ C - E = (1 - b2 / (b1 + f2)) * z + b2 / (b1 + f2) * z' := by
  have hd : 0 < b1 + f2 := by linarith
  have e1 : f1 = b1 + f2 - b2 := by linarith
  have eC : C = E + (f1 * z + b2 * z') / (b1 + f2) := by
    field_simp; rw [e1] at hC ⊢; linear_combination -hC
  refine ⟨?_, ?_, by positivity, ?_, ?_⟩
  · field_simp; rw [e1]; ring
  · rw [eC]; field_simp; rw [e1]; ring
  · rw [div_lt_one hd]; linarith
  · rw [eC]; field_simp; rw [e1]; ring

/-- the effective one-way fluxes of a route, up and down -/
noncomputable def Arch.up (A : Arch τ ε) (w : A.Re → ℝ) (c : A.Cpx) : ℝ := w (c, 0) * w (c, 2) / (w (c, 1) + w (c, 2))
noncomputable def Arch.down (A : Arch τ ε) (w : A.Re → ℝ) (c : A.Cpx) : ℝ := w (c, 1) * w (c, 3) / (w (c, 1) + w (c, 2))

/-- a tangent vector at the one-way fluxes w: z on the free species, q on the substrate parts of the complexes -/
structure Tan (w : A.Re → ℝ) (z : A.Free → ℝ) (q : A.Cpx → ℝ) : Prop where
  pos : ∀ r, 0 < w r
  net : ∀ c, w (c, 0) - w (c, 1) = A.up w c - A.down w c ∧ w (c, 2) - w (c, 3) = w (c, 0) - w (c, 1)
  bal : ∀ t i, ∑ e : A.act t i, (A.up w ⟨t, i, e⟩ - A.down w ⟨t, i, e⟩) = 0
  step : ∀ t i, ∑ e : A.act t i, ((A.up w ⟨t, i, e⟩ - A.down w ⟨t, i, e⟩) * z e.1 + A.up w ⟨t, i, e⟩ * z (.inr ⟨t, i.castSucc⟩) - A.down w ⟨t, i, e⟩ * z (.inr ⟨t, i.succ⟩)) = 0
  mid : ∀ c, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ q c = (1 - θ) * z (A.low c) + θ * z (A.high c)

theorem Tan.kin {w : A.Re → ℝ} {z : A.Free → ℝ} {q : A.Cpx → ℝ} (H : Tan w z q) : A.Kin z := by
  have p := H.pos
  intro t i u v huv hE
  exact step_lt univ ⟨⟨_, (A.hact t i).choose_spec⟩, mem_univ _⟩ (fun e : A.act t i => A.up w ⟨t, i, e⟩) (fun e => A.down w ⟨t, i, e⟩) (fun e => z e.1) u v _ _
    (fun e _ => div_pos (mul_pos (p _) (p _)) (add_pos (p _) (p _))) (fun e _ => div_pos (mul_pos (p _) (p _)) (add_pos (p _) (p _))) huv (fun e _ => hE e.1 e.2) (H.bal t i) (H.step t i)

/-- a tangent vector of the network at positive steady fluxes w -/
theorem tan_of (w : A.Re → ℝ) (hw : ∀ r, 0 < w r) (hws : ∀ s, ∑ r, A.net.stoich s r * w r = 0) (z : A.Sp → ℝ)
    (h1 : ∀ s, ∑ r, A.net.stoich s r * (w r * ∑ t, (A.net.reactant r t : ℝ) * z t) = 0) : Tan w (fun f => z (.inl f)) (fun c => z (.inr c) - z (.inl (A.enz c))) := by
  set g : A.Re → ℝ := fun r => w r * ∑ t, (A.net.reactant r t : ℝ) * z t with hg
  have hgv : ∀ r, g r = w r * ((A.lhs r).map z).sum := by
    intro r; rw [← sum_count]; simp only [hg]; congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hr : ∀ c : A.Cpx, _ := fun c => route_step (w (c, 0)) (w (c, 1)) (w (c, 2)) (w (c, 3)) (z (.inl (A.enz c))) (z (.inl (A.low c))) (z (.inl (A.high c))) (z (.inr c))
    (hw _) (hw _) (hw _) (hw _) (bal_cpx A w hws c) (by have := bal_cpx A g h1 c; simp only [hgv] at this; simpa [Arch.lhs] using this)
  refine ⟨hw, fun c => ⟨(hr c).1, (bal_cpx A w hws c).symm⟩, fun t i => ?_, fun t i => ?_, fun c => ⟨_, (hr c).2.2⟩⟩
  · rw [← bal_rung A w hws t i]; exact Finset.sum_congr rfl (fun e _ => (hr _).1.symm)
  · rw [← bal_rung A g h1 t i]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    have := (hr ⟨t, i, e⟩).2.1
    refine Eq.trans this.symm ?_
    rw [hgv, hgv]; simp [Arch.lhs]

/-- **the general criterion, safe side, for a class Q of fluxes** that contains with w all fluxes with the same means and smaller net fluxes -/
theorem safe_class (Q : (A.Re → ℝ) → Prop) (hQ : ∀ w, (∀ r, 0 < w r) → (∀ s, ∑ r, A.net.stoich s r * w r = 0) → Q w → ∀ τ', 0 ≤ τ' → τ' ≤ 1 → Q (shrink A.rev w τ')) (W : ℝ) (hW : 0 < W)
    (hno : ∀ (w : A.Re → ℝ) (z : A.Free → ℝ) (q : A.Cpx → ℝ) (lo hi : τ → ℝ), Q w → Tan w z q → (∀ t k, lo t ≤ z (.inr ⟨t, k⟩) ∧ z (.inr ⟨t, k⟩) ≤ hi t) →
      (∀ t, ∃ k k', lo t = z (.inr ⟨t, k⟩) ∧ hi t = z (.inr ⟨t, k'⟩)) → (∀ C, A.ClosedC W lo hi z q C → ∀ l, C l) → ∀ f, z f = 0)
    (k : A.Re → ℝ) (x : A.Sp → ℝ) (hst : A.net.PosSteadyState k x) (hload : A.LoadLE x (1 / W)) (hq : Q (A.net.rate k x)) : StableSign (A.net.jac k x) A.net.rank := by
  obtain ⟨hk, hx, hst⟩ := hst
  have hrp : ∀ r, 0 < A.net.rate k x r := fun r => mul_pos (hk r) (Finset.prod_pos (fun s _ => pow_pos (hx s) _))
  rw [jac_eq]
  refine stable_of_kernel A.net A.rev A.rev_rev A.lhs_rev x hx _ hrp hst ?_
  rintro w ⟨τ', τ0, τ1, rfl⟩ hw hws z y h1 h2
  have hQw := hQ _ hrp hst hq τ' τ0 τ1
  set w := shrink A.rev (A.net.rate k x) τ'
  have hmin : ∀ t, ∃ k, ∀ j, z (.inl (.inr ⟨t, k⟩)) ≤ z (.inl (.inr ⟨t, j⟩)) := fun t => Finite.exists_min (fun k => z (.inl (.inr ⟨t, k⟩)))
  have hmax : ∀ t, ∃ k, ∀ j, z (.inl (.inr ⟨t, j⟩)) ≤ z (.inl (.inr ⟨t, k⟩)) := fun t => Finite.exists_max (fun k => z (.inl (.inr ⟨t, k⟩)))
  choose kl hkl using hmin
  choose kh hkh using hmax
  have hT := tan_of w hw hws z h1
  have hf := hno w (fun f => z (.inl f)) (fun c => z (.inr c) - z (.inl (A.enz c))) (fun t => z (.inl (.inr ⟨t, kl t⟩))) (fun t => z (.inl (.inr ⟨t, kh t⟩))) hQw hT (fun t k => ⟨hkl t k, hkh t k⟩) (fun t => ⟨_, _, rfl, rfl⟩) ?_
  · rintro (f | c)
    · exact hf f
    · obtain ⟨θ, _, _, e⟩ := hT.mid c
      have a := hf (A.enz c); have b := hf (A.low c); have d := hf (A.high c)
      simp only [a, b, d] at e; linarith
  · intro C hC
    refine propagate W hW x hx (fun f => z (.inl f)) (fun c => z (.inr c) - z (.inl (A.enz c))) _ _ (fun t k => ⟨hkl t k, hkh t k⟩) (fun c => ?_) (fun f => Or.inr ?_) C (fun y' _ => ?_) hC
    · obtain ⟨θ, a, b, e⟩ := hT.mid c; exact ⟨θ, a.le, b.le, e⟩
    · have h := hload f
      unfold loading Arch.cat at h
      rw [Finset.sum_image (fun a _ b _ h => by injection h), div_le_div_iff₀ (hx _) hW] at h
      linarith
    · have := law A y' (fun s => x s * z s) y h2
      rw [← this]; refine Finset.sum_congr rfl (fun s _ => ?_)
      cases s <;> simp

/-- the rules for tiers imply the rules for complexes -/
theorem Tan.closed {w : A.Re → ℝ} {z : A.Free → ℝ} {q : A.Cpx → ℝ} (T : Tan w z q) {W : ℝ} {lo hi : τ → ℝ} (h1 : ∀ t k, lo t ≤ z (.inr ⟨t, k⟩) ∧ z (.inr ⟨t, k⟩) ≤ hi t)
    {C : ε ⊕ τ → Prop} (hC : A.Closed W lo hi z C) : A.ClosedC W lo hi z q C := ⟨hC.m, hC.e, fun c h h' => by
  obtain ⟨θ, a, b, e⟩ := T.mid c
  have p := h1 c.1 c.2.1.castSucc; have r := h1 c.1 c.2.1.succ
  have b' : 0 ≤ 1 - θ := by linarith
  have s1 : lo c.1 ≤ q c := by
    rw [e]; have := mul_le_mul_of_nonneg_left p.1 b'; have := mul_le_mul_of_nonneg_left r.1 a.le; unfold Arch.low Arch.high; linarith
  have s2 : q c ≤ hi c.1 := by
    rw [e]; have := mul_le_mul_of_nonneg_left p.2 b'; have := mul_le_mul_of_nonneg_left r.2 a.le; unfold Arch.low Arch.high; linarith
  exact hC.s c.1 _ _ c.2.2.2 h (h'.imp (fun h => ⟨h.1, s1.trans h.2⟩) (fun h => ⟨h.1, h.2.trans s2⟩))⟩

/-- **the general criterion, safe side** -/
theorem safe_of (W : ℝ) (hW : 0 < W)
    (hno : ∀ (z : A.Free → ℝ) (lo hi : τ → ℝ), A.Kin z → (∀ t k, lo t ≤ z (.inr ⟨t, k⟩) ∧ z (.inr ⟨t, k⟩) ≤ hi t) →
      (∀ t, ∃ k k', lo t = z (.inr ⟨t, k⟩) ∧ hi t = z (.inr ⟨t, k'⟩)) →
      (∀ C, A.Closed W lo hi z C → ∀ l, C l) → ∀ f, z f = 0) : A.Safe (1 / W) := fun k x hst hl =>
  safe_class (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) W hW (fun _ z _ lo hi _ T h1 h2 h3 => hno z lo hi T.kin h1 h2 fun C hC => h3 C (T.closed h1 hC)) k x hst hl trivial
end
end EL.Gen
