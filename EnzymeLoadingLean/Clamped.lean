/-
  **Theorem 5, the last sentence**: the n-site cycle with the kinase clamped.

  `safe_clamped`: the criterion for a network in which the amount of one external enzyme e is held fixed.  This is the original network with z_e = 0 and without the law of e, so e counts as explained,
  and its loading does not matter.  For one tier the argument of `tier_cert` works without change: the tier has both signs, so 0 lies in [-hi/ω, -lo/ω], too.
-/
import EnzymeLoadingLean.Modules

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

variable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] {A : Arch τ ε}

/-- **the general criterion, safe side, one enzyme clamped** -/
theorem safe_clamped (e : ε) (W : ℝ) (hW : 0 < W)
    (hno : ∀ (z : A.Free → ℝ) (lo hi : τ → ℝ), A.Kin z → z (.inl e) = 0 → (∀ t k, lo t ≤ z (.inr ⟨t, k⟩) ∧ z (.inr ⟨t, k⟩) ≤ hi t) → (∀ t, ∃ k k', lo t = z (.inr ⟨t, k⟩) ∧ hi t = z (.inr ⟨t, k'⟩)) →
      (∀ C, C (.inl e) → A.Closed W lo hi z C → ∀ l, C l) → ∀ f, z f = 0)
    (k : A.Re → ℝ) (x : {s : A.Sp // s ≠ .inl (.inl e)} → ℝ) (hst : (A.clamp e).PosSteadyState k x)
    (hload : ∀ f (hf : f ≠ .inl e), W * ∑ c with A.enz c = f, x ⟨.inr c, by simp⟩ ≤ x ⟨.inl f, by simpa using hf⟩) : StableSign ((A.clamp e).jac k x) (A.clamp e).rank := by
  obtain ⟨hk, hx, hst⟩ := hst
  have hrp : ∀ r, 0 < (A.clamp e).rate k x r := fun r => mul_pos (hk r) (Finset.prod_pos (fun s _ => pow_pos (hx s) _))
  rw [jac_eq]
  refine stable_of_kernel (A.clamp e) A.rev A.rev_rev (fun r => funext fun s => congrFun (A.lhs_rev r) s.1) x hx _ hrp hst ?_
  intro w _ hw hws z y h1 h2
  -- the equation of e follows from the others
  have row : ∀ g : A.Re → ℝ, (∀ s : {s : A.Sp // s ≠ .inl (.inl e)}, ∑ r, (A.clamp e).stoich s r * g r = 0) → ∀ s, ∑ r, A.net.stoich s r * g r = 0 := fun g hg s => by
    by_cases hs : s = .inl (.inl e)
    · subst hs
      have h := law A (fun l => if l = .inl e then 1 else 0) (fun s => ∑ r, A.net.stoich s r * g r) g (fun _ => rfl)
      rw [Finset.sum_eq_single (.inl (.inl e)) (fun s _ hs => by rw [show ∑ r, A.net.stoich s r * g r = 0 from hg ⟨s, hs⟩, mul_zero]) (fun h => absurd (mem_univ _) h)] at h
      simpa [Arch.psi, Arch.lw] using h
    · exact hg ⟨s, hs⟩
  let Z : A.Sp → ℝ := fun s => if h : s ≠ .inl (.inl e) then z ⟨s, h⟩ else 0
  let X : A.Sp → ℝ := fun s => if h : s ≠ .inl (.inl e) then x ⟨s, h⟩ else 1
  have Ze : Z (.inl (.inl e)) = 0 := by simp [Z]
  have hX : ∀ s, 0 < X s := fun s => by simp only [X]; split_ifs <;> first | exact hx _ | exact one_pos
  have hsum : ∀ r, ∑ t, (A.net.reactant r t : ℝ) * Z t = ∑ t, ((A.clamp e).reactant r t : ℝ) * z t := fun r => by
    have e1 : ∑ t, ((A.clamp e).reactant r t : ℝ) * z t = ∑ t : {s : A.Sp // s ≠ .inl (.inl e)}, (A.net.reactant r t.1 : ℝ) * Z t.1 := Finset.sum_congr rfl (fun t _ => by simp only [Z, dite_eq_left t.2]; rfl)
    rw [e1, ← Finset.sum_subtype (univ.filter (fun s : A.Sp => s ≠ .inl (.inl e))) (by simp) (fun t => (A.net.reactant r t : ℝ) * Z t)]
    exact (Finset.sum_filter_of_ne (p := fun s : A.Sp => s ≠ .inl (.inl e)) (fun s _ hs (h : s = .inl (.inl e)) => hs (by rw [h, Ze, mul_zero]))).symm
  have T := tan_of w hw (row w hws) Z (row _ (fun s => by simp only [hsum]; exact h1 s))
  have hmin : ∀ t, ∃ k, ∀ j, Z (.inl (.inr ⟨t, k⟩)) ≤ Z (.inl (.inr ⟨t, j⟩)) := fun t => Finite.exists_min (fun k => Z (.inl (.inr ⟨t, k⟩)))
  have hmax : ∀ t, ∃ k, ∀ j, Z (.inl (.inr ⟨t, j⟩)) ≤ Z (.inl (.inr ⟨t, k⟩)) := fun t => Finite.exists_max (fun k => Z (.inl (.inr ⟨t, k⟩)))
  choose kl hkl using hmin
  choose kh hkh using hmax
  have b := fun t k => And.intro (hkl t k) (hkh t k)
  have hf := hno (fun f => Z (.inl f)) (fun t => Z (.inl (.inr ⟨t, kl t⟩))) (fun t => Z (.inl (.inr ⟨t, kh t⟩))) T.kin Ze b (fun t => ⟨_, _, rfl, rfl⟩) (fun C hC hcl => by
    refine propagate W hW X hX (fun f => Z (.inl f)) (fun c => Z (.inr c) - Z (.inl (A.enz c))) _ _ b (fun c => ?_) (fun f => ?_) C (fun y' hy => ?_) (T.closed b hcl)
    · obtain ⟨θ, a, b, e⟩ := T.mid c; exact ⟨θ, a.le, b.le, e⟩
    · by_cases h : f = .inl e
      · left; rw [h]; exact Ze
      · right
        have a1 : X (.inl f) = x ⟨.inl f, by simpa using h⟩ := dite_eq_left (by simpa using h)
        have a2 : ∀ c, X (.inr c) = x ⟨.inr c, by simp⟩ := fun c => dite_eq_left (by simp)
        rw [a1]; simp only [a2]; exact hload f h
    · have hl := law A y' (fun s => ∑ r, A.net.stoich s r * y r) y (fun _ => rfl)
      rw [← hl]; refine Finset.sum_congr rfl (fun s _ => ?_)
      have e1 : Sum.elim (fun f => Z (.inl f)) (fun c => Z (.inr c) - Z (.inl (A.enz c)) + Z (.inl (A.enz c))) s = Z s := by cases s <;> simp
      rw [e1]
      by_cases hs : s = .inl (.inl e)
      · subst hs; rw [show A.psi y' (.inl (.inl e)) = 0 from hy _ hC, zero_mul, zero_mul]
      · congr 1
        have := h2 ⟨s, hs⟩
        simp only [X, Z, dite_eq_left hs]; exact this)
  have hZ : ∀ s, Z s = 0 := by
    rintro (f | c)
    · exact hf f
    · obtain ⟨θ, _, _, e'⟩ := T.mid c
      have a := hf (A.enz c); have b := hf (A.low c); have d := hf (A.high c)
      simp only [a, b, d] at e'; linarith
  intro s
  have := hZ s.1; simp only [Z, dite_eq_left s.2] at this; exact this

/-- **Theorem 5 of the paper, the last sentence** -/
theorem Theorem5_clamped : EL.Statement.T5C := by
  intro n hn W hW hn1 k x hst hload
  have a1 : ∀ i, (netKP 1 one_pos n hn).act 0 i = {.inl 0, .inl 1} := fun i => act1 n hn 0 i
  refine safe_clamped (A := netKP 1 one_pos n hn) 0 W hW (fun z lo hi hK hz h1 h2 hC => ?_) k x hst (fun f hf => ?_)
  · have hω : 0 < W + 1 := by linarith
    -- the tier has both signs and explains the phosphatase
    have mix : lo 0 ≤ 0 ∧ 0 ≤ hi 0 := by
      by_contra h
      have r := hC (fun l => l = .inl 0) rfl ⟨fun t p q => (h (Subsingleton.elim t 0 ▸ ⟨p, q⟩)).elim, fun t i e he hc h' => ?_, fun t i e he hc _ => by cases hc⟩ (.inr 0)
      · cases r
      · obtain rfl : t = 0 := Subsingleton.elim _ _
        rw [a1] at he
        rcases mem_insert.1 he with rfl | he
        · rw [hz] at h'; rcases h' with h' | h' <;> linarith [h'.2.1]
        · rw [mem_singleton.1 he] at hc; simp [Arch.lw] at hc
    have sP : Sr (W + 1) (lo 0) (hi 0) (z (.inl 1)) := by
      have r := hC (fun l => l = .inl 1 → Sr (W + 1) (lo 0) (hi 0) (z (.inl 1))) (fun h => by simp at h) ⟨fun t _ _ h => by simp at h, fun t i e he _ _ h => by simp at h, fun t i e he _ h' h => ?_⟩ (.inl 1) rfl
      · exact r
      · obtain rfl : t = 0 := Subsingleton.elim _ _
        rw [a1] at he
        rcases mem_insert.1 he with rfl | he
        · simp [Arch.lw] at h
        · rw [mem_singleton.1 he] at h'; exact h'
    obtain ⟨k1, k2, e1, e2⟩ := h2 0
    have w := own_zero (n 0 : ℝ) (W + 1) (lo 0) (hi 0) 0 (z (.inl 1)) (by exact_mod_cast hn 0) (by linarith) mix.1 mix.2 (Or.inl ⟨le_rfl, by linarith [mix.1]⟩) sP (fun u v huv p q _ => by
      rw [e1, e2]
      exact tier_lt z 0 u v huv (fun i => hK 0 i u v huv (fun e he => by
        rw [a1] at he; rcases mem_insert.1 he with rfl | he
        · rw [hz]; exact p
        · rw [mem_singleton.1 he]; exact q)) k1 k2)
    rintro (e | ⟨t, j⟩)
    · fin_cases e; exacts [hz, w.2.2.2]
    · obtain rfl : t = 0 := Subsingleton.elim _ _
      have := h1 0 j; rw [w.1, w.2.1] at this; exact le_antisymm this.2 this.1
  · rcases f with e | ⟨t, j⟩
    · fin_cases e
      · exact absurd rfl hf
      · rw [div_le_div_iff₀ (hst.2.1 _) hW, one_mul, mul_comm] at hload; exact hload
    · rw [Finset.sum_eq_zero (fun c hc => ?_), mul_zero]
      · exact (hst.2.1 _).le
      · have hc := (mem_filter.1 hc).2
        obtain ⟨t', i, e, he⟩ := c
        obtain rfl : t' = 0 := Subsingleton.elim _ _
        rw [a1] at he; have hc : e = _ := hc; rw [hc] at he; simp at he
end EL.Gen
