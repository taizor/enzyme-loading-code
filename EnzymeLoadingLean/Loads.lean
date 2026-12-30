/-
  **The general criterion with a bound for each enzyme.**  The same as `Gen.lean`, `GenUnsafe.lean` and `Connect.lean`, with a number W f for every enzyme f in place of one W:
  the loading of f is at most 1/W f, and the rule (S) for f has the factor W f + 1.  The proofs are the same, line by line.
-/
import EnzymeLoadingLean.Modules
import EnzymeLoadingLean.GraphStatement

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network Filter Topology

section
variable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε)

/-- the rules (M), (E), (S) for a set of laws C; lo, hi: the extremes of the tiers -/
structure Arch.ClosedV (W : A.Free → ℝ) (lo hi : τ → ℝ) (z : A.Free → ℝ) (C : ε ⊕ τ → Prop) : Prop where
  m : ∀ t, lo t ≤ 0 → 0 ≤ hi t → C (.inr t)
  e : ∀ t i, ∀ e ∈ A.act t i, C (A.lw e) → ((hi t < 0 ∧ 0 < z e ∧ -hi t ≤ z e) ∨ (0 < lo t ∧ z e < 0 ∧ lo t ≤ -z e)) → C (.inr t)
  s : ∀ t i, ∀ e ∈ A.act t i, C (.inr t) → ((0 ≤ z e ∧ lo t ≤ -((W e + 1) * z e)) ∨ (z e ≤ 0 ∧ -((W e + 1) * z e) ≤ hi t)) → C (A.lw e)

/-- the same with the rule (S) for each complex: q c is the value of the substrate part of the complex c -/
structure Arch.ClosedCV (W : A.Free → ℝ) (lo hi : τ → ℝ) (z : A.Free → ℝ) (q : A.Cpx → ℝ) (C : ε ⊕ τ → Prop) : Prop where
  m : ∀ t, lo t ≤ 0 → 0 ≤ hi t → C (.inr t)
  e : ∀ t i, ∀ e ∈ A.act t i, C (A.lw e) → ((hi t < 0 ∧ 0 < z e ∧ -hi t ≤ z e) ∨ (0 < lo t ∧ z e < 0 ∧ lo t ≤ -z e)) → C (.inr t)
  s : ∀ c, C (.inr c.1) → ((0 ≤ z (A.enz c) ∧ q c ≤ -((W (A.enz c) + 1) * z (A.enz c))) ∨ (z (A.enz c) ≤ 0 ∧ -((W (A.enz c) + 1) * z (A.enz c)) ≤ q c)) → C (A.lw (A.enz c))

variable {A}

/-- **the propagation theorem**: x z satisfies all laws and every enzyme is loaded at most 1/W: a closed set of laws is everything -/
theorem propagateV (W : A.Free → ℝ) (hW : ∀ f, 0 < W f) (x : A.Sp → ℝ) (hx : ∀ s, 0 < x s) (z : A.Free → ℝ) (qC : A.Cpx → ℝ) (lo hi : τ → ℝ)
    (hlo : ∀ t k, lo t ≤ z (.inr ⟨t, k⟩) ∧ z (.inr ⟨t, k⟩) ≤ hi t)
    (hcpx : ∀ c, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ qC c = (1 - θ) * z (A.low c) + θ * z (A.high c))
    (hl : ∀ f, z f = 0 ∨ W f * ∑ c with A.enz c = f, x (.inr c) ≤ x (.inl f)) (C : ε ⊕ τ → Prop)
    (hlaw : ∀ y, (∀ l, C l → y l = 0) → ∑ s, A.psi y s * (x s * Sum.elim z (fun c => qC c + z (A.enz c)) s) = 0) (H : A.ClosedCV W lo hi z qC C) : ∀ l, C l := by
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
  let q : A.Cpx → ℝ := fun c => (y (A.lw (A.enz c)) + y (.inr c.1)) * (qC c + z (A.enz c)) + W (A.enz c) * (y (A.lw (A.enz c)) * z (A.enz c))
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
    exact packet_pos (W (A.enz c)) (lo c.1) (hi c.1) _ (z (A.enz c)) _ (y (.inr c.1)) _ (C (.inr c.1)) (hW _) hs1 hs2 (hfy (A.enz c)) (hty c.1)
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
    have h1 : ∑ c, x (.inr c) * (W (A.enz c) * (y (A.lw (A.enz c)) * z (A.enz c))) ≤ ∑ f, A.psi y (.inl f) * (x (.inl f) * z f) := by
      rw [← Finset.sum_fiberwise univ A.enz]
      refine Finset.sum_le_sum (fun f _ => ?_)
      rcases hl f with h0 | hl
      · refine le_of_eq ?_
        rw [h0, mul_zero, mul_zero]
        exact Finset.sum_eq_zero (fun c hc => by rw [(mem_filter.1 hc).2, h0, mul_zero, mul_zero, mul_zero])
      have h2 := mul_le_mul_of_nonneg_left hl (hf0 f)
      calc _ = ∑ c with A.enz c = f, x (.inr c) * (W f * (y (A.lw f) * z f)) := Finset.sum_congr rfl (fun c hc => by rw [(mem_filter.1 hc).2])
        _ = y (A.lw f) * z f * (W f * ∑ c with A.enz c = f, x (.inr c)) := by rw [← Finset.sum_mul]; ring
        _ ≤ _ := h2.trans (le_of_eq (by simp only [Arch.psi]; ring))
    have h3 : ∑ c, x (.inr c) * q c = ∑ c, A.psi y (.inr c) * (x (.inr c) * (qC c + z (A.enz c))) + ∑ c, x (.inr c) * (W (A.enz c) * (y (A.lw (A.enz c)) * z (A.enz c))) := by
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

/-- **the general criterion, safe side, for a class Q of fluxes** that contains with w all fluxes with the same means and smaller net fluxes -/
theorem safe_classV (Q : (A.Re → ℝ) → Prop) (hQ : ∀ w, (∀ r, 0 < w r) → (∀ s, ∑ r, A.net.stoich s r * w r = 0) → Q w → ∀ τ', 0 ≤ τ' → τ' ≤ 1 → Q (shrink A.rev w τ')) (W : A.Free → ℝ) (hW : ∀ f, 0 < W f)
    (hno : ∀ (w : A.Re → ℝ) (z : A.Free → ℝ) (q : A.Cpx → ℝ) (lo hi : τ → ℝ), Q w → Tan w z q → (∀ t k, lo t ≤ z (.inr ⟨t, k⟩) ∧ z (.inr ⟨t, k⟩) ≤ hi t) →
      (∀ t, ∃ k k', lo t = z (.inr ⟨t, k⟩) ∧ hi t = z (.inr ⟨t, k'⟩)) → (∀ C, A.ClosedCV W lo hi z q C → ∀ l, C l) → ∀ f, z f = 0)
    (k : A.Re → ℝ) (x : A.Sp → ℝ) (hst : A.net.PosSteadyState k x) (hload : A.LoadAt x W) (hq : Q (A.net.rate k x)) : StableSign (A.net.jac k x) A.net.rank := by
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
    refine propagateV W hW x hx (fun f => z (.inl f)) (fun c => z (.inr c) - z (.inl (A.enz c))) _ _ (fun t k => ⟨hkl t k, hkh t k⟩) (fun c => ?_) (fun f => Or.inr ?_) C (fun y' _ => ?_) hC
    · obtain ⟨θ, a, b, e⟩ := hT.mid c; exact ⟨θ, a.le, b.le, e⟩
    · have h := hload f
      unfold loading Arch.cat at h
      rw [Finset.sum_image (fun a _ b _ h => by injection h), div_le_div_iff₀ (hx _) (hW _)] at h
      linarith
    · have := law A y' (fun s => x s * z s) y h2
      rw [← this]; refine Finset.sum_congr rfl (fun s _ => ?_)
      cases s <;> simp

/-- the rules for tiers imply the rules for complexes -/
theorem Tan.closedV {w : A.Re → ℝ} {z : A.Free → ℝ} {q : A.Cpx → ℝ} (T : Tan w z q) {W : A.Free → ℝ} {lo hi : τ → ℝ} (h1 : ∀ t k, lo t ≤ z (.inr ⟨t, k⟩) ∧ z (.inr ⟨t, k⟩) ≤ hi t)
    {C : ε ⊕ τ → Prop} (hC : A.ClosedV W lo hi z C) : A.ClosedCV W lo hi z q C := ⟨hC.m, hC.e, fun c h h' => by
  obtain ⟨θ, a, b, e⟩ := T.mid c
  have p := h1 c.1 c.2.1.castSucc; have r := h1 c.1 c.2.1.succ
  have b' : 0 ≤ 1 - θ := by linarith
  have s1 : lo c.1 ≤ q c := by
    rw [e]; have := mul_le_mul_of_nonneg_left p.1 b'; have := mul_le_mul_of_nonneg_left r.1 a.le; unfold Arch.low Arch.high; linarith
  have s2 : q c ≤ hi c.1 := by
    rw [e]; have := mul_le_mul_of_nonneg_left p.2 b'; have := mul_le_mul_of_nonneg_left r.2 a.le; unfold Arch.low Arch.high; linarith
  exact hC.s c.1 _ _ c.2.2.2 h (h'.imp (fun h => ⟨h.1, s1.trans h.2⟩) (fun h => ⟨h.1, h.2.trans s2⟩))⟩

/-- **the general criterion, safe side** -/
theorem safe_ofV (W : A.Free → ℝ) (hW : ∀ f, 0 < W f)
    (hno : ∀ (z : A.Free → ℝ) (lo hi : τ → ℝ), A.Kin z → (∀ t k, lo t ≤ z (.inr ⟨t, k⟩) ∧ z (.inr ⟨t, k⟩) ≤ hi t) →
      (∀ t, ∃ k k', lo t = z (.inr ⟨t, k⟩) ∧ hi t = z (.inr ⟨t, k'⟩)) →
      (∀ C, A.ClosedV W lo hi z C → ∀ l, C l) → ∀ f, z f = 0) : A.SafeAt W := fun k x hst hl =>
  safe_classV (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) W hW (fun _ z _ lo hi _ T h1 h2 h3 => hno z lo hi T.kin h1 h2 fun C hC => h3 C (T.closedV h1 hC)) k x hst hl trivial
end

section
variable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε)

/-- the open convex cone of the states with every loading < 1/W -/
def Arch.OmV (W : A.Free → ℝ) : Set (A.Sp → ℝ) := {x | (∀ s, 0 < x s) ∧ ∀ f, W f * ∑ c with A.enz c = f, x (.inr c) < x (.inl f)}

/-- the laws forced by the strict rules -/
inductive Arch.ForcedV (A : Arch τ ε) (W : A.Free → ℝ) (z : A.Free → ℝ) (d : τ → A.Free → Prop) : ε ⊕ τ → Prop
  | m (t : τ) (k k' : Fin (A.n t + 1)) : z (.inr ⟨t, k⟩) * z (.inr ⟨t, k'⟩) < 0 → Arch.ForcedV A W z d (.inr t)
  | e (t : τ) (e : A.Free) (i : Fin (A.n t)) (k k' : Fin (A.n t + 1)) : e ∈ A.act t i → (k = i.castSucc ∨ k = i.succ) → d t e → Arch.ForcedV A W z d (A.lw e) →
      (z (.inr ⟨t, k⟩) + z e) * z (.inr ⟨t, k'⟩) < 0 → Arch.ForcedV A W z d (.inr t)
  | s (t : τ) (e : A.Free) (i : Fin (A.n t)) (k : Fin (A.n t + 1)) : e ∈ A.act t i → (k = i.castSucc ∨ k = i.succ) → ¬ d t e → Arch.ForcedV A W z d (.inr t) →
      (z (.inr ⟨t, k⟩) + (W e + 1) * z e) * z e < 0 → Arch.ForcedV A W z d (A.lw e)

theorem Om_openV (W : A.Free → ℝ) : IsOpen (A.OmV W) := by
  have e : A.OmV W = (⋂ s, {x | 0 < x s}) ∩ ⋂ f : A.Free, {x | W f * ∑ c with A.enz c = f, x (.inr c) < x (.inl f)} := by ext x; simp [Arch.OmV]
  rw [e]
  refine (isOpen_iInter_of_finite (fun s => isOpen_lt continuous_const (continuous_apply s))).inter
    (isOpen_iInter_of_finite (fun E => isOpen_lt ?_ (continuous_apply _)))
  exact continuous_const.mul (continuous_finsetSum _ (fun s _ => continuous_apply _))

theorem Om_addV (W : A.Free → ℝ) (x q : A.Sp → ℝ) (hx : x ∈ A.OmV W) (h1 : ∀ s, 0 ≤ q s) (h2 : ∀ f, W f * ∑ c with A.enz c = f, q (.inr c) ≤ q (.inl f)) (t : ℝ) (ht : 0 ≤ t) :
    (fun s => x s + t * q s) ∈ A.OmV W := by
  refine ⟨fun s => by have := hx.1 s; have := mul_nonneg ht (h1 s); linarith, fun f => ?_⟩
  have a := hx.2 f; have b := mul_le_mul_of_nonneg_left (h2 f) ht
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; nlinarith

theorem Om_convexV (W : A.Free → ℝ) : Convex ℝ (A.OmV W) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun s => ?_, fun f => ?_⟩
  · have h1 := hx.1 s; have h2 := hy.1 s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with h | h
    · subst h; have : b = 1 := by linarith
      subst this; simpa using h2
    · have := mul_pos h h1; have := mul_nonneg hb h2.le; linarith
  · have h1 := hx.2 f; have h2 := hy.2 f
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rcases ha.eq_or_lt with h | h
    · subst h; have : b = 1 := by linarith
      subst this; simpa using h2
    · have a1 := mul_lt_mul_of_pos_left h1 h; have a2 := mul_le_mul_of_nonneg_left h2.le hb; nlinarith

theorem Om_nonemptyV (W : A.Free → ℝ) (hW : ∀ f, 0 < W f) : ∃ x, x ∈ A.OmV W := by
  let N : ℝ := Fintype.card A.Cpx
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨Sum.elim (fun f => W f * N + 1) (fun _ => 1), fun s => by rcases s with f | c <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> [exact add_pos_of_nonneg_of_pos (mul_nonneg (hW f).le hN) one_pos; exact one_pos], fun f => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, sum_const, nsmul_eq_mul, mul_one]
  have : ((univ.filter (fun c => A.enz c = f)).card : ℝ) ≤ N := Nat.cast_le.2 (Finset.card_le_univ (univ.filter (fun c => A.enz c = f)))
  have := mul_le_mul_of_nonneg_left this (hW f).le; linarith

variable {A}

theorem dir_leV (W : A.Free → ℝ) (hW : ∀ f, 0 < W f) (z : A.Sp → ℝ) (ψ : (A.Sp → ℝ) →ₗ[ℝ] ℝ) (h : ∀ x ∈ A.OmV W, ψ (fun s => x s * z s) < 0)
    (q : A.Sp → ℝ) (h1 : ∀ s, 0 ≤ q s) (h2 : ∀ f, W f * ∑ c with A.enz c = f, q (.inr c) ≤ q (.inl f)) : ψ (fun s => q s * z s) ≤ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx⟩ := Om_nonemptyV A W hW
  set a := ψ (fun s => x s * z s) with hA
  set b := ψ (fun s => q s * z s) with hB
  have hA0 : a < 0 := h x hx
  have e := h _ (Om_addV A W x q hx h1 h2 (-a / b) (div_nonneg (by linarith) hc.le))
  have e2 : (fun s => (x s + -a / b * q s) * z s) = (fun s => x s * z s) + (-a / b) • (fun s => q s * z s) := by
    ext s; simp; ring
  rw [e2, map_add, map_smul, smul_eq_mul, ← hA, ← hB, div_mul_cancel₀ _ hc.ne'] at e
  linarith

theorem dir_freeV (W : A.Free → ℝ) (hW : ∀ f, 0 < W f) (z : A.Sp → ℝ) (ψ : (A.Sp → ℝ) →ₗ[ℝ] ℝ) (h : ∀ x ∈ A.OmV W, ψ (fun s => x s * z s) < 0)
    (f : A.Free) : ψ (Pi.single (.inl f) 1) * z (.inl f) ≤ 0 := by
  have := dir_leV W hW z ψ h (Pi.single (.inl f) 1) (fun t => by by_cases a : t = .inl f <;> simp [Pi.single_apply, a]) (fun g => by
    rw [Finset.sum_eq_zero (fun c _ => by simp [Pi.single_apply]), mul_zero]
    by_cases a : g = f <;> simp [Pi.single_apply, a])
  rw [fun_eq] at this
  simpa [Pi.single_apply] using this

/-- a complex together with W times its enzyme -/
theorem dir_cpxV (W : A.Free → ℝ) (hW : ∀ f, 0 < W f) (z : A.Sp → ℝ) (ψ : (A.Sp → ℝ) →ₗ[ℝ] ℝ) (h : ∀ x ∈ A.OmV W, ψ (fun s => x s * z s) < 0)
    (c : A.Cpx) : ψ (Pi.single (.inr c) 1) * z (.inr c) + W (A.enz c) * (ψ (Pi.single (.inl (A.enz c)) 1) * z (.inl (A.enz c))) ≤ 0 := by
  have := dir_leV W hW z ψ h (Sum.elim (fun f => if f = A.enz c then W (A.enz c) else 0) (fun c' => if c' = c then 1 else 0))
    (fun s => by rcases s with s | s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> first | exact (hW _).le | positivity) (fun f => by
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_ite_eq', mem_filter, mem_univ, true_and]
      by_cases a : A.enz c = f
      · simp [a]
      · simp [a, Ne.symm a])
  rw [fun_eq, Fintype.sum_sum_type] at this
  simp only [Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true] at this
  linarith

/-- **the general criterion, unsafe side, with given effective fluxes φ (up) and β (down)** -/
theorem unsafe_fluxV (W : A.Free → ℝ) (hW : ∀ f, 0 < W f) (z : A.Free → ℝ) (φ β : A.Cpx → ℝ) (hφ : ∀ c, 0 < φ c) (hβ : ∀ c, 0 < β c) (sJ : ∀ t i, ∑ e ∈ (A.act t i).attach, (φ ⟨t, i, e⟩ - β ⟨t, i, e⟩) = 0)
    (sz : ∀ t i, ∑ e ∈ (A.act t i).attach, ((φ ⟨t, i, e⟩ - β ⟨t, i, e⟩) * z e.1 + φ ⟨t, i, e⟩ * z (.inr ⟨t, i.castSucc⟩) - β ⟨t, i, e⟩ * z (.inr ⟨t, i.succ⟩)) = 0) (d : τ → A.Free → Prop) (hF : ∀ l, A.ForcedV W z d l) (hne : ∃ f, z f ≠ 0)
    (W0 : ℝ) (hW0 : 0 < W0) (hsafe : A.Safe (1 / W0)) :
    ∃ (k : A.Re → ℝ) (x : A.Sp → ℝ), A.net.PosSteadyState k x ∧ x ∈ A.OmV W ∧ (-1 : ℝ) ^ A.net.rank * er (A.net.jac k x) A.net.rank < 0 ∧
      ∀ c, A.net.rate k x (c, 0) - A.net.rate k x (c, 1) = φ c - β c ∧ A.net.rate k x (c, 0) * A.net.rate k x (c, 2) * β c = A.net.rate k x (c, 1) * A.net.rate k x (c, 3) * φ c := by
  classical
  -- the position of the critical complexes
  have hpos : ∀ t (i : Fin (A.n t)) (e : A.Free), ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      (d t e → (∃ k k' : Fin (A.n t + 1), (k = i.castSucc ∨ k = i.succ) ∧ (z (.inr ⟨t, k⟩) + z e) * z (.inr ⟨t, k'⟩) < 0) →
        ∃ k' : Fin (A.n t + 1), ((1 - θ) * z (.inr ⟨t, i.castSucc⟩) + θ * z (.inr ⟨t, i.succ⟩) + z e) * z (.inr ⟨t, k'⟩) < 0) ∧
      (¬ d t e → (∃ k : Fin (A.n t + 1), (k = i.castSucc ∨ k = i.succ) ∧ (z (.inr ⟨t, k⟩) + (W e + 1) * z e) * z e < 0) →
        ((1 - θ) * z (.inr ⟨t, i.castSucc⟩) + θ * z (.inr ⟨t, i.succ⟩) + (W e + 1) * z e) * z e < 0) := by
    intro t i e
    by_cases hd : d t e
    · by_cases h : ∃ k k' : Fin (A.n t + 1), (k = i.castSucc ∨ k = i.succ) ∧ (z (.inr ⟨t, k⟩) + z e) * z (.inr ⟨t, k'⟩) < 0
      · obtain ⟨k, k', hk, h⟩ := h
        obtain ⟨θ, h1, h2, h3⟩ := near_form z t i k hk _ _ h
        exact ⟨θ, h1, h2, fun _ _ => ⟨k', h3⟩, fun h' => absurd hd h'⟩
      · exact ⟨1 / 2, by norm_num, by norm_num, fun _ h' => absurd h' h, fun h' => absurd hd h'⟩
    · by_cases h : ∃ k : Fin (A.n t + 1), (k = i.castSucc ∨ k = i.succ) ∧ (z (.inr ⟨t, k⟩) + (W e + 1) * z e) * z e < 0
      · obtain ⟨k, hk, h⟩ := h
        obtain ⟨θ, h1, h2, h3⟩ := near_form z t i k hk _ _ h
        exact ⟨θ, h1, h2, fun h' => absurd h' hd, fun _ _ => h3⟩
      · exact ⟨1 / 2, by norm_num, by norm_num, fun h' => absurd h' hd, fun _ h' => absurd h' h⟩
  choose θ0 t1 t2 pE pS using hpos
  let θ : A.Cpx → ℝ := fun c => θ0 c.1 c.2.1 (A.enz c)
  have hθ0 : ∀ c, 0 < θ c := fun c => t1 _ _ _
  have hθ1 : ∀ c, θ c < 1 := fun c => t2 _ _ _
  -- the fluxes
  have hfl : ∀ c : A.Cpx, _ := fun c => route_flux (φ c) (β c) (θ c) (z (A.enz c)) (z (A.low c)) (z (A.high c)) (hφ _) (hβ _) (hθ0 c) (hθ1 c)
  choose f1 b1 f2 b2 p1 q1 p2 q2 rt s1 s2 u1 u2 using hfl
  let w : A.Re → ℝ := fun r => ![f1 r.1, b1 r.1, f2 r.1, b2 r.1] r.2
  have hw : ∀ r, 0 < w r := by
    rintro ⟨c, j⟩
    fin_cases j
    · exact p1 c
    · exact q1 c
    · exact p2 c
    · exact q2 c
  let Z : A.Sp → ℝ := Sum.elim z (fun c => z (A.enz c) + ((1 - θ c) * z (A.low c) + θ c * z (A.high c)))
  have hws : ∀ s, ∑ r, A.net.stoich s r * w r = 0 :=
    bal_of w (fun c => φ c - β c) (fun c => s1 c) (fun c => s2 c) (fun t i => sJ t i)
  have hz1 : ∀ s, ∑ r, A.net.stoich s r * (w r * ∑ t, (A.net.reactant r t : ℝ) * Z t) = 0 := by
    have hgv : ∀ r, w r * ∑ t, (A.net.reactant r t : ℝ) * Z t = w r * ((A.lhs r).map Z).sum := by
      intro r; rw [← sum_count]; congr 1
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    simp only [hgv]
    refine bal_of _ (fun c => (φ c - β c) * z (A.enz c) + φ c * z (A.low c) - β c * z (A.high c)) (fun c => ?_) (fun c => ?_) (fun t i => sz t i)
    · rw [← u1 c]; simp [Arch.lhs, w, Z]
    · rw [← u2 c]; simp [Arch.lhs, w, Z]
  -- a state in the cone
  have hex : ∃ x ∈ A.OmV W, (fun s => x s * Z s) ∈ A.Rg := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ψ, hR, hneg⟩ := separate Z A.Rg (A.OmV W) (Om_convexV A W) (Om_openV A W) hcon
    let Y : ε ⊕ τ → ℝ := Sum.elim (fun e => ψ (Pi.single (.inl (.inl e)) 1)) (fun t => ψ (Pi.single (.inl (.inr ⟨t, 0⟩)) 1))
    have hY : ∀ f : A.Free, ψ (Pi.single (.inl f) 1) = Y (A.lw f) := by
      rintro (e | ⟨t, k⟩)
      · rfl
      · exact ann_forms ψ hR t k
    have fF : ∀ f : A.Free, Y (A.lw f) * z f ≤ 0 := fun f => by have := dir_freeV W hW Z ψ hneg f; rwa [hY] at this
    have fC : ∀ c : A.Cpx, (Y (A.lw (A.enz c)) + Y (.inr c.1)) * (z (A.enz c) + ((1 - θ c) * z (A.low c) + θ c * z (A.high c))) + W (A.enz c) * (Y (A.lw (A.enz c)) * z (A.enz c)) ≤ 0 := fun c => by
      have h := dir_cpxV W hW Z ψ hneg c
      rw [(ann ψ hR c).1, hY, hY] at h; exact h
    have hall : ∀ l, Y l = 0 := by
      intro l
      induction hF l with
      | m t k k' h => exact two_zero _ _ _ (fF (.inr ⟨t, k⟩)) (fF (.inr ⟨t, k'⟩)) h
      | e t e i k k' he hk hd _ h ih =>
        obtain ⟨k', h'⟩ := pE t i e hd ⟨k, k', hk, h⟩
        have hc := fC ⟨t, i, ⟨e, he⟩⟩
        have e2 : A.enz ⟨t, i, ⟨e, he⟩⟩ = e := rfl
        rw [e2, ih] at hc
        refine two_zero _ _ _ ?_ (fF (.inr ⟨t, k'⟩)) h'
        simp only [θ, e2] at hc
        unfold Arch.low Arch.high at hc; linarith
      | s t e i k he hk hd _ h ih =>
        have h' := pS t i e hd ⟨k, hk, h⟩
        have hc := fC ⟨t, i, ⟨e, he⟩⟩
        have e2 : A.enz ⟨t, i, ⟨e, he⟩⟩ = e := rfl
        rw [e2] at hc; simp only [ih] at hc
        refine two_zero _ _ _ ?_ (fF e) h'
        simp only [θ, e2] at hc
        unfold Arch.low Arch.high at hc; linarith
    have hall' : ∀ s, ψ (Pi.single s 1) = 0 := by
      rintro (f | c)
      · rw [hY, hall]
      · rw [(ann ψ hR c).1, hY, hY, hall, hall, add_zero]
    obtain ⟨x, hx⟩ := Om_nonemptyV A W hW
    have := hneg x hx
    rw [fun_eq] at this
    simp [hall'] at this
  obtain ⟨x0, hx0, y0, hy0⟩ := hex
  -- a safe state with the same fluxes
  have hrate : ∀ x : A.Sp → ℝ, (∀ s, 0 < x s) → ∃ k : A.Re → ℝ, (∀ r, 0 < k r) ∧ A.net.rate k x = w := by
    intro x hx
    have hprod : ∀ r, 0 < ∏ s, x s ^ A.net.reactant r s := fun r => Finset.prod_pos (fun s _ => pow_pos (hx s) _)
    exact ⟨fun r => w r / ∏ s, x s ^ A.net.reactant r s, fun r => div_pos (hw r) (hprod r), by
      ext r; unfold RNetwork.rate; exact div_mul_cancel₀ _ (hprod r).ne'⟩
  obtain ⟨x1, hx1⟩ := Om_nonempty A W0 hW0
  obtain ⟨k1, hk1, hr1⟩ := hrate x1 hx1.1
  have st1 := hsafe k1 x1 ⟨hk1, hx1.1, by rw [hr1]; exact hws⟩ (fun f => by
    unfold loading Arch.cat
    rw [Finset.sum_image (fun a _ b _ h => by injection h), div_le_div_iff₀ (hx1.1 _) hW0]
    linarith [hx1.2 f])
  rw [jac_eq, hr1] at st1
  obtain ⟨f, hf⟩ := hne
  obtain ⟨x, hxO, hxp, hxn⟩ := exists_negative A.net w x1 st1 (A.OmV W) (Om_openV A W) x0 hx0 hx0.1 Z y0 hz1
    (fun s => (congrFun hy0 s).symm) ⟨.inl f, hf⟩
  obtain ⟨k, hk, hr⟩ := hrate x hxp
  exact ⟨k, x, ⟨hk, hxp, by rw [hr]; exact hws⟩, hxO, by rw [jac_eq, hr]; exact hxn, fun c => by rw [hr]; exact ⟨s1 c, rt c⟩⟩

/-- **the general criterion, unsafe side** -/
theorem unsafe_ofV (W : A.Free → ℝ) (hW : ∀ f, 0 < W f) (z : A.Free → ℝ) (hz : A.Kin z) (d : τ → A.Free → Prop) (hF : ∀ l, A.ForcedV W z d l) (hne : ∃ f, z f ≠ 0)
    (W0 : ℝ) (hW0 : 0 < W0) (hsafe : A.Safe (1 / W0)) :
    ∃ (k : A.Re → ℝ) (x : A.Sp → ℝ), A.net.PosSteadyState k x ∧ x ∈ A.OmV W ∧ (-1 : ℝ) ^ A.net.rank * er (A.net.jac k x) A.net.rank < 0 := by
  have hflux := fun t (i : Fin (A.n t)) => flux (A.act t i).attach (Finset.attach_nonempty_iff.2 (A.hact t i)) (fun e => z e.1) (z (.inr ⟨t, i.castSucc⟩)) (z (.inr ⟨t, i.succ⟩))
    (fun u v huv h => hz t i u v huv (fun e he => h ⟨e, he⟩ (mem_attach _ _)))
  choose φ β hφ hβ sJ sz using hflux
  obtain ⟨k, x, a, b, c, _⟩ := unsafe_fluxV W hW z (fun c => φ c.1 c.2.1 c.2.2) (fun c => β c.1 c.2.1 c.2.2) (fun _ => hφ _ _ _) (fun _ => hβ _ _ _) sJ sz d hF hne W0 hW0 hsafe
  exact ⟨k, x, a, b, c⟩


/-- closed under the strict rules, between the laws in L -/
structure StrictV (A : Arch τ ε) (W : A.Free → ℝ) (L : ε ⊕ τ → Prop) (z : A.Free → ℝ) (d : τ → A.Free → Prop) (C : ε ⊕ τ → Prop) : Prop where
  m : ∀ t (k k' : Fin (A.n t + 1)), L (.inr t) → z (.inr ⟨t, k⟩) * z (.inr ⟨t, k'⟩) < 0 → C (.inr t)
  e : ∀ t (i : Fin (A.n t)) (k k' : Fin (A.n t + 1)), ∀ e ∈ A.act t i, (k = i.castSucc ∨ k = i.succ) → d t e → L (.inr t) → L (A.lw e) → C (A.lw e) →
    (z (.inr ⟨t, k⟩) + z e) * z (.inr ⟨t, k'⟩) < 0 → C (.inr t)
  s : ∀ t (i : Fin (A.n t)) (k : Fin (A.n t + 1)), ∀ e ∈ A.act t i, (k = i.castSucc ∨ k = i.succ) → ¬ d t e → L (.inr t) → L (A.lw e) → C (.inr t) →
    (z (.inr ⟨t, k⟩) + (W e + 1) * z e) * z e < 0 → C (A.lw e)

/-- **a witness on T** -/
structure WitV (A : Arch τ ε) (W : A.Free → ℝ) (T : Finset τ) (z : A.Free → ℝ) (d : τ → A.Free → Prop) : Prop where
  ne : T.Nonempty
  kin : ∀ t ∈ T, ∀ i, Step A z t i
  out : ∀ t ∉ T, ∀ k k', z (.inr ⟨t, k⟩) = z (.inr ⟨t, k'⟩)
  forced : ∀ C, StrictV A W (Laws A T) z d C → ∀ l, Laws A T l → C l

/-- a value outside the forms of T is not 0 -/
theorem WitV.ne0 {W : A.Free → ℝ} {T : Finset τ} {z d} (H : WitV A W T z d) (f : A.Free) (hf : Laws A T (A.lw f)) (h : ∀ t ∈ T, A.lw f ≠ .inr t) : z f ≠ 0 := by
  intro h0
  have same : ∀ g : A.Free, A.lw g = A.lw f → z g = 0 := by
    rintro (e | ⟨t, k⟩) hg <;> rcases f with e' | ⟨t', k'⟩
    · obtain rfl : e = e' := by simpa [Arch.lw] using hg
      exact h0
    · cases hg
    · cases hg
    · obtain rfl : t = t' := by simpa [Arch.lw] using hg
      rw [H.out t (fun ht => h t ht rfl) k k']; exact h0
  have tl : ∀ t, Laws A T (.inr t) → .inr t = A.lw f → False ∨ t ∉ T := fun t _ e => Or.inr (fun ht => h t ht e.symm)
  -- the laws of T without the one of f are closed
  have r := H.forced (fun l => l ≠ A.lw f) ⟨fun t k k' _ h1 h2 => ?_, fun t i k k' e _ _ _ _ _ _ h1 h2 => ?_, fun t i k e _ _ _ _ _ _ h1 h2 => ?_⟩ _ hf
  · exact r rfl
  · rw [same (.inr ⟨t, k⟩) h2, zero_mul] at h1; exact lt_irrefl _ h1
  · rw [same (.inr ⟨t, k'⟩) h2, mul_zero] at h1; exact lt_irrefl _ h1
  · rw [same e h2, mul_zero] at h1; exact lt_irrefl _ h1

/-- **no value is 0 after a small move** -/
theorem WitV.move {W : A.Free → ℝ} {T : Finset τ} {z d} (H : WitV A W T z d) : ∃ z', WitV A W T z' d ∧ ∀ f, Laws A T (A.lw f) → z' f ≠ 0 := by
  classical
  let c : A.Free → ℝ := fun f => if ∃ t ∈ T, A.lw f = .inr t then 1 else 0
  let p : ℝ → A.Free → ℝ := fun δ f => z f + δ * c f
  have p0 : ∀ f, p 0 f = z f := fun f => by simp [p]
  have pc : ∀ f, Continuous fun δ => p δ f := fun f => by simp only [p]; fun_prop
  have cf : ∀ t k k', c (.inr ⟨t, k⟩) = c (.inr ⟨t, k'⟩) := fun t k k' => rfl
  have neg : ∀ g : ℝ → ℝ, Continuous g → g 0 < 0 → ∀ᶠ δ in 𝓝 (0 : ℝ), g δ < 0 := fun g hg h => (hg.tendsto 0).eventually (gt_mem_nhds h)
  have E1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (t : τ) (k k' : Fin (A.n t + 1)), z (.inr ⟨t, k⟩) * z (.inr ⟨t, k'⟩) < 0 → p δ (.inr ⟨t, k⟩) * p δ (.inr ⟨t, k'⟩) < 0 := by
    simp only [eventually_all]; intro t k k'
    exact fun h => neg (fun δ => p δ (.inr ⟨t, k⟩) * p δ (.inr ⟨t, k'⟩)) ((pc _).mul (pc _)) (by simpa only [p0] using h)
  have E2 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (t : τ) (k k' : Fin (A.n t + 1)) (e : A.Free), (z (.inr ⟨t, k⟩) + z e) * z (.inr ⟨t, k'⟩) < 0 → (p δ (.inr ⟨t, k⟩) + p δ e) * p δ (.inr ⟨t, k'⟩) < 0 := by
    simp only [eventually_all]; intro t k k' e
    exact fun h => neg (fun δ => (p δ (.inr ⟨t, k⟩) + p δ e) * p δ (.inr ⟨t, k'⟩)) (((pc _).add (pc _)).mul (pc _)) (by simpa only [p0] using h)
  have E3 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (t : τ) (k : Fin (A.n t + 1)) (e : A.Free), (z (.inr ⟨t, k⟩) + (W e + 1) * z e) * z e < 0 → (p δ (.inr ⟨t, k⟩) + (W e + 1) * p δ e) * p δ e < 0 := by
    simp only [eventually_all]; intro t k e
    exact fun h => neg (fun δ => (p δ (.inr ⟨t, k⟩) + (W e + 1) * p δ e) * p δ e) (((pc _).add (continuous_const.mul (pc _))).mul (pc _)) (by simpa only [p0] using h)
  have E4 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (t : τ) (i : Fin (A.n t)) (e e' : A.Free), |z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩)| < z e - z e' → |z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩)| < p δ e - p δ e' := by
    simp only [eventually_all]; intro t i e e'
    exact fun h => (neg (fun δ => |z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩)| - (p δ e - p δ e')) (continuous_const.sub ((pc _).sub (pc _)))
      (by simpa only [p0, sub_neg] using h)).mono (fun _ h' => sub_neg.1 h')
  have E5 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ f, z f ≠ 0 → p δ f ≠ 0 := by
    simp only [eventually_all]; intro f; exact fun hf => ((pc f).tendsto 0).eventually (isOpen_ne.mem_nhds (show p 0 f ≠ 0 by rw [p0]; exact hf))
  obtain ⟨δ, ⟨⟨h1, h2, h3, h4, h5⟩, hδ⟩⟩ := (((E1.and (E2.and (E3.and (E4.and E5)))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioi 0)).exists
  have hδ : 0 < δ := hδ
  have st : ∀ t (i : Fin (A.n t)), p δ (.inr ⟨t, i.succ⟩) - p δ (.inr ⟨t, i.castSucc⟩) = z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩) := fun t i => by
    simp only [p, cf t i.succ i.castSucc]; ring
  refine ⟨p δ, ⟨H.ne, fun t ht i => ?_, fun t ht k k' => ?_, fun C hC => H.forced C ⟨fun t k k' a b => hC.m t k k' a (h1 t k k' b), fun t i k k' e a b c d' f g => hC.e t i k k' e a b c d' f g ∘ h2 t k k' e,
    fun t i k e a b c d' f g => hC.s t i k e a b c d' f g ∘ h3 t k e⟩⟩, fun f hf => ?_⟩
  · rcases H.kin t ht i with h | ⟨e, he, e', he', h⟩
    · left; have := st t i; rw [h, sub_self] at this; linarith
    · right; exact ⟨e, he, e', he', by rw [st]; exact h4 t i e e' h⟩
  · simp only [p, cf t k k', H.out t ht k k']
  · by_cases hz : z f = 0
    · have hc : ∃ t ∈ T, A.lw f = .inr t := by
        by_contra h; push Not at h; exact H.ne0 f hf h hz
      simp only [p, hz, c, ite_eq_left hc]; linarith
    · exact h5 f hz

/-- a witness on all tiers -/
theorem WitV.whole {W : A.Free → ℝ} {T : Finset τ} {z d} (H : WitV A W T z d) (hT : ∀ t, t ∈ T) : A.Kin z ∧ (∀ l, A.ForcedV W z d l) ∧ ∃ f, z f ≠ 0 := by
  have all : ∀ l, Laws A T l := by
    rintro (e | t)
    · obtain ⟨t, i, h⟩ := A.hext e; exact Or.inr ⟨t, hT t, i, _, h, rfl⟩
    · exact Or.inl ⟨t, hT t, rfl⟩
  refine ⟨fun t i u v huv hE => ?_, fun l => H.forced _ ⟨fun t k k' _ => .m t k k', fun t i k k' e he hk hd _ _ => .e t e i k k' he hk hd, fun t i k e he hk hd _ _ => .s t e i k he hk hd⟩ l (all l), ?_⟩
  · rcases H.kin t (hT t) i with r | ⟨e, he, e', he', r⟩
    · rw [r, sub_self, abs_zero]; linarith
    · linarith [(hE e he).2, (hE e' he').1]
  · obtain ⟨t, _⟩ := H.ne
    by_contra h; push Not at h
    exact H.forced (fun _ => False) ⟨fun _ _ _ _ a => by simp [h] at a, fun _ _ _ _ _ _ _ _ _ _ a _ => a, fun _ _ _ _ _ _ _ _ _ a _ => a⟩ (.inr t) (all _)

/-- the state of the extension: the laws in L have their values -/
structure ExtV (A : Arch τ ε) (W : A.Free → ℝ) (T : Finset τ) (L : ε ⊕ τ → Prop) (z : A.Free → ℝ) (d : τ → A.Free → Prop) : Prop where
  sub : ∀ l, Laws A T l → L l
  kin : ∀ t ∈ T, ∀ i, Step A z t i
  out : ∀ t ∉ T, ∀ k k', z (.inr ⟨t, k⟩) = z (.inr ⟨t, k'⟩)
  forced : ∀ C, StrictV A W L z d C → ∀ l, L l → C l
  ne : ∀ f, L (A.lw f) → z f ≠ 0

open Classical in
/-- **one more law** -/
theorem ExtV.add {W : A.Free → ℝ} {T : Finset τ} {L : ε ⊕ τ → Prop} {z d} (H : ExtV A W T L z d) (l' : ε ⊕ τ) (hl : ¬ L l') (v : ℝ) (hv : v ≠ 0)
    (h : ∀ C, StrictV A W (fun l => L l ∨ l = l') (fun f => if A.lw f = l' then v else z f) (fun t e => if .inr t = l' then True else if A.lw e = l' then False else d t e) C → (∀ l, L l → C l) → C l') :
    ∃ z' d', ExtV A W T (fun l => L l ∨ l = l') z' d' := by
  have ne : ∀ l, L l → l ≠ l' := fun l h e => hl (by rwa [e] at h)
  have old : ∀ f, L (A.lw f) → (if A.lw f = l' then v else z f) = z f := fun f hf => ite_eq_right (ne _ hf)
  have oldt : ∀ t k, L (.inr t) → (if A.lw (.inr ⟨t, k⟩) = l' then v else z (.inr ⟨t, k⟩)) = z (.inr ⟨t, k⟩) := fun t k hf => ite_eq_right (ne (.inr t) hf)
  have od : ∀ t (e : A.Free), L (.inr t) → L (A.lw e) → (if .inr t = l' then True else if A.lw e = l' then False else d t e) = d t e := fun t e h1 h2 => by
    rw [ite_eq_right (ne _ h1), ite_eq_right (ne _ h2)]
  have key : ∀ C, StrictV A W (fun l => L l ∨ l = l') (fun f => if A.lw f = l' then v else z f) (fun t e => if .inr t = l' then True else if A.lw e = l' then False else d t e) C → ∀ l, L l → C l := fun C hC =>
    H.forced C ⟨fun t k k' a b => hC.m t k k' (Or.inl a) (by rw [oldt _ _ a, oldt _ _ a]; exact b),
      fun t i k k' e a b c d1 d2 g b' => hC.e t i k k' e a b (by rw [od t e d1 d2]; exact c) (Or.inl d1) (Or.inl d2) g (by rw [oldt _ _ d1, oldt _ _ d1, old _ d2]; exact b'),
      fun t i k e a b c d1 d2 g b' => hC.s t i k e a b (by rw [od t e d1 d2]; exact c) (Or.inl d1) (Or.inl d2) g (by rw [oldt _ _ d1, old _ d2]; exact b')⟩
  refine ⟨fun f => if A.lw f = l' then v else z f, fun t e => if .inr t = l' then True else if A.lw e = l' then False else d t e, ⟨fun l a => Or.inl (H.sub l a), fun t ht i => ?_, fun t ht k k' => ?_, fun C hC l hL => ?_, fun f hf => ?_⟩⟩
  · have a : ∀ k, L (A.lw (.inr ⟨t, k⟩)) := fun k => H.sub _ (Or.inl ⟨t, ht, rfl⟩)
    have b : ∀ e ∈ A.act t i, L (A.lw e) := fun e he => H.sub _ (Or.inr ⟨t, ht, i, e, he, rfl⟩)
    unfold Step; beta_reduce
    rw [old _ (a _), old _ (a _)]
    rcases H.kin t ht i with c | ⟨e, he, e', he', c⟩
    exacts [Or.inl c, Or.inr ⟨e, he, e', he', by rw [old _ (b e he), old _ (b e' he')]; exact c⟩]
  · change (if (.inr t : ε ⊕ τ) = l' then v else _) = if (.inr t : ε ⊕ τ) = l' then v else _
    rw [H.out t ht k k']
  · rcases hL with hL | rfl
    exacts [key C hC l hL, h C hC (key C hC)]
  · by_cases e : A.lw f = l'
    · simp only [ite_eq_left e]; exact hv
    · simp only [ite_eq_right e]; exact H.ne f (hf.resolve_right e)

/-- **the extension to a connected network** -/
theorem extendV {W : A.Free → ℝ} (hW : ∀ f, 0 < W f) (hA : A.Connected) {T : Finset τ} {z d} (H : WitV A W T z d) : ∃ z' d', A.Kin z' ∧ (∀ l, A.ForcedV W z' d' l) ∧ ∃ f, z' f ≠ 0 := by
  classical
  obtain ⟨z0, H0, hne⟩ := H.move
  have grow : ∀ (m : ℕ) (L : ε ⊕ τ → Prop) z d, ExtV A W T L z d → (univ.filter fun l => ¬ L l).card ≤ m → ∃ z d, ExtV A W T (fun _ => True) z d := by
    intro m
    induction m with
    | zero =>
      intro L z d h hm
      have : ∀ l, L l := fun l => by
        by_contra hc
        have : l ∈ univ.filter fun l => ¬ L l := by simpa using hc
        rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hm)] at this; exact absurd this (notMem_empty _)
      have e : L = fun _ => True := by funext l; simpa using this l
      exact ⟨z, d, e ▸ h⟩
    | succ m ih =>
      intro L z d h hm
      by_cases hall : ∀ l, L l
      · have e : L = fun _ => True := by funext l; simpa using hall l
        exact ⟨z, d, e ▸ h⟩
      obtain ⟨t0, ht0⟩ := H.ne
      -- a law outside L next to a law in L
      have : ∃ t i, ∃ e ∈ A.act t i, ¬ (L (.inr t) ↔ L (A.lw e)) := by
        by_contra hc; push Not at hc
        exact hall (hA L ⟨_, h.sub _ (Or.inl ⟨t0, ht0, rfl⟩)⟩ hc)
      obtain ⟨t, i, e, he, hnot⟩ := this
      have less : ∀ l', ¬ L l' → (univ.filter fun l => ¬ (L l ∨ l = l')).card ≤ m := fun l' hl' => by
        have : (univ.filter fun l => ¬ (L l ∨ l = l')) ⊂ univ.filter fun l => ¬ L l := by
          refine (Finset.ssubset_iff_of_subset (fun l hl => ?_)).2 ⟨l', by simpa using hl', by simp⟩
          simp only [mem_filter, mem_univ, true_and] at hl ⊢; exact fun h => hl (Or.inl h)
        have := Finset.card_lt_card this; omega
      have hω : 0 < W e + 1 := by linarith [hW e]
      by_cases ht : L (.inr t)
      · -- the enzyme is new
        have hle : ¬ L (A.lw e) := fun h' => hnot ⟨fun _ => h', fun _ => ht⟩
        have zt := h.ne (.inr ⟨t, i.castSucc⟩) ht
        obtain ⟨z', d', h'⟩ := h.add (A.lw e) hle (-z (.inr ⟨t, i.castSucc⟩) / (2 * (W e + 1))) (div_ne_zero (neg_ne_zero.2 zt) (by linarith)) (fun C hC hL => by
          have ne : (.inr t : ε ⊕ τ) ≠ A.lw e := fun e' => hle (e' ▸ ht)
          refine hC.s t i i.castSucc e he (Or.inl rfl) (by simp [ne]) (Or.inl ht) (Or.inr rfl) (hL _ ht) ?_
          rw [ite_eq_right (show A.lw (.inr ⟨t, i.castSucc⟩) ≠ A.lw e from ne), ite_eq_left rfl]
          have e1 : (z (.inr ⟨t, i.castSucc⟩) + (W e + 1) * (-z (.inr ⟨t, i.castSucc⟩) / (2 * (W e + 1)))) * (-z (.inr ⟨t, i.castSucc⟩) / (2 * (W e + 1))) = -(z (.inr ⟨t, i.castSucc⟩) ^ 2 / (4 * (W e + 1))) := by field_simp; ring
          rw [e1]; exact neg_neg_of_pos (by positivity))
        exact ih _ _ _ h' (by convert less _ hle)
      · -- the tier is new
        have hle : L (A.lw e) := by by_contra h'; exact hnot ⟨fun h => absurd h ht, fun h => absurd h h'⟩
        have ze := h.ne e hle
        obtain ⟨z', d', h'⟩ := h.add (.inr t) ht (-z e / 2) (div_ne_zero (neg_ne_zero.2 ze) two_ne_zero) (fun C hC hL => by
          have ne : A.lw e ≠ .inr t := fun e' => ht (e' ▸ hle)
          refine hC.e t i i.castSucc i.castSucc e he (Or.inl rfl) (by simp) (Or.inr rfl) (Or.inl hle) (hL _ hle) ?_
          rw [ite_eq_right ne, ite_eq_left (show A.lw (.inr ⟨t, i.castSucc⟩) = .inr t from rfl)]
          nlinarith [mul_self_pos.2 ze])
        exact ih _ _ _ h' (by convert less _ ht)
  obtain ⟨z', d', h⟩ := grow _ (Laws A T) z0 d ⟨fun _ h => h, H0.kin, H0.out, H0.forced, hne⟩ le_rfl
  refine ⟨z', d', fun t i u v huv hE => ?_, fun l => h.forced _ ⟨fun t k k' _ => .m t k k', fun t i k k' e he hk hd _ _ => .e t e i k k' he hk hd, fun t i k e he hk hd _ _ => .s t e i k he hk hd⟩ l trivial, ?_⟩
  · have r : Step A z' t i := if ht : t ∈ T then h.kin t ht i else Or.inl (h.out t ht _ _)
    rcases r with r | ⟨e, he, e', he', r⟩
    · rw [r, sub_self, abs_zero]; linarith
    · linarith [(hE e he).2, (hE e' he').1]
  · obtain ⟨t, _⟩ := H.ne; exact ⟨.inr ⟨t, 0⟩, h.ne _ trivial⟩

end
end EL.Gen
