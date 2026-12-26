/-
  **The general criterion, unsafe side.**  `Forced`: the laws that are forced to have the coefficient 0 by the strict rules (M), (E), (S);
  on every tier each enzyme uses one of the rules (E), (S) only (d), at a form of a step on which it acts.

  `unsafe_of`: if z satisfies the kinematic condition and every law is forced, then some positive steady state with all loadings < 1/W has
  the wrong sign, provided the network is safe at some small loading.  The proof is the dual of `propagate`: if no state x with x z in
  the range of S existed, a hyperplane would give a coefficient for each law, and the rules make them 0 one after the other.
-/
import EnzymeLoadingLean.Gen
import EnzymeLoadingLean.Eigen

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

variable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε)

/-- the open convex cone of the states with every loading < 1/W -/
def Arch.Om (W : ℝ) : Set (A.Sp → ℝ) := {x | (∀ s, 0 < x s) ∧ ∀ f, W * ∑ c with A.enz c = f, x (.inr c) < x (.inl f)}

/-- the laws forced by the strict rules -/
inductive Arch.Forced (A : Arch τ ε) (W : ℝ) (z : A.Free → ℝ) (d : τ → A.Free → Prop) : ε ⊕ τ → Prop
  | m (t : τ) (k k' : Fin (A.n t + 1)) : z (.inr ⟨t, k⟩) * z (.inr ⟨t, k'⟩) < 0 → Arch.Forced A W z d (.inr t)
  | e (t : τ) (e : A.Free) (i : Fin (A.n t)) (k k' : Fin (A.n t + 1)) : e ∈ A.act t i → (k = i.castSucc ∨ k = i.succ) → d t e → Arch.Forced A W z d (A.lw e) →
      (z (.inr ⟨t, k⟩) + z e) * z (.inr ⟨t, k'⟩) < 0 → Arch.Forced A W z d (.inr t)
  | s (t : τ) (e : A.Free) (i : Fin (A.n t)) (k : Fin (A.n t + 1)) : e ∈ A.act t i → (k = i.castSucc ∨ k = i.succ) → ¬ d t e → Arch.Forced A W z d (.inr t) →
      (z (.inr ⟨t, k⟩) + (W + 1) * z e) * z e < 0 → Arch.Forced A W z d (A.lw e)

theorem Om_open (W : ℝ) : IsOpen (A.Om W) := by
  have e : A.Om W = (⋂ s, {x | 0 < x s}) ∩ ⋂ f : A.Free, {x | W * ∑ c with A.enz c = f, x (.inr c) < x (.inl f)} := by ext x; simp [Arch.Om]
  rw [e]
  refine (isOpen_iInter_of_finite (fun s => isOpen_lt continuous_const (continuous_apply s))).inter
    (isOpen_iInter_of_finite (fun E => isOpen_lt ?_ (continuous_apply _)))
  exact continuous_const.mul (continuous_finsetSum _ (fun s _ => continuous_apply _))

theorem Om_add (W : ℝ) (x q : A.Sp → ℝ) (hx : x ∈ A.Om W) (h1 : ∀ s, 0 ≤ q s) (h2 : ∀ f, W * ∑ c with A.enz c = f, q (.inr c) ≤ q (.inl f)) (t : ℝ) (ht : 0 ≤ t) :
    (fun s => x s + t * q s) ∈ A.Om W := by
  refine ⟨fun s => by have := hx.1 s; have := mul_nonneg ht (h1 s); linarith, fun f => ?_⟩
  have a := hx.2 f; have b := mul_le_mul_of_nonneg_left (h2 f) ht
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; nlinarith

theorem Om_convex (W : ℝ) : Convex ℝ (A.Om W) := by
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

theorem Om_nonempty (W : ℝ) (hW : 0 < W) : ∃ x, x ∈ A.Om W := by
  let N : ℝ := Fintype.card A.Cpx
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨Sum.elim (fun _ => W * N + 1) (fun _ => 1), fun s => by rcases s with f | c <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> positivity, fun f => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, sum_const, nsmul_eq_mul, mul_one]
  have : ((univ.filter (fun c => A.enz c = f)).card : ℝ) ≤ N := Nat.cast_le.2 (Finset.card_le_univ (univ.filter (fun c => A.enz c = f)))
  have := mul_le_mul_of_nonneg_left this hW.le; linarith

/-! ### functionals that vanish on the range of S -/

noncomputable def Arch.Rg : Submodule ℝ (A.Sp → ℝ) := LinearMap.range (Matrix.mulVecLin A.net.stoich)

variable {A}

theorem fun_eq (ψ : (A.Sp → ℝ) →ₗ[ℝ] ℝ) (v : A.Sp → ℝ) : ψ v = ∑ s, ψ (Pi.single s 1) * v s := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [show (Pi.single s (v s) : A.Sp → ℝ) = v s • Pi.single s 1 by rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]

theorem ann (ψ : (A.Sp → ℝ) →ₗ[ℝ] ℝ) (h : ∀ v ∈ A.Rg, ψ v = 0) (c : A.Cpx) :
    ψ (Pi.single (.inr c) 1) = ψ (Pi.single (.inl (A.enz c)) 1) + ψ (Pi.single (.inl (A.low c)) 1) ∧
      ψ (Pi.single (.inr c) 1) = ψ (Pi.single (.inl (A.enz c)) 1) + ψ (Pi.single (.inl (A.high c)) 1) := by
  have key : ∀ r : A.Re, ∑ s, ψ (Pi.single s 1) * A.net.stoich s r = 0 := by
    intro r
    rw [← fun_eq ψ (fun s => A.net.stoich s r)]
    exact h _ ⟨Pi.single r 1, by ext s; simp⟩
  have hc : ∀ j, ∑ s, ψ (Pi.single s 1) * ∑ r, A.net.stoich s r * (if r = (c, j) then 1 else 0) = 0 := fun j => by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]; exact key _
  have h0 := hc 0; have h2 := hc 2
  rw [test_sum, Finset.sum_eq_single c (fun c' _ hc => by simp [hc]) (fun h => absurd (mem_univ _) h)] at h0 h2
  simp at h0 h2
  exact ⟨by linarith, by linarith⟩

/-- such a functional has one value on the forms of a tier -/
theorem ann_forms (ψ : (A.Sp → ℝ) →ₗ[ℝ] ℝ) (h : ∀ v ∈ A.Rg, ψ v = 0) (t : τ) (k : Fin (A.n t + 1)) :
    ψ (Pi.single (.inl (.inr ⟨t, k⟩)) 1) = ψ (Pi.single (.inl (.inr ⟨t, 0⟩)) 1) := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    obtain ⟨e, he⟩ := A.hact t k
    obtain ⟨a, b⟩ := ann ψ h ⟨t, k, ⟨e, he⟩⟩
    exact (add_left_cancel (a.symm.trans b)).symm

theorem dir_le (W : ℝ) (hW : 0 < W) (z : A.Sp → ℝ) (ψ : (A.Sp → ℝ) →ₗ[ℝ] ℝ) (h : ∀ x ∈ A.Om W, ψ (fun s => x s * z s) < 0)
    (q : A.Sp → ℝ) (h1 : ∀ s, 0 ≤ q s) (h2 : ∀ f, W * ∑ c with A.enz c = f, q (.inr c) ≤ q (.inl f)) : ψ (fun s => q s * z s) ≤ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx⟩ := Om_nonempty A W hW
  set a := ψ (fun s => x s * z s) with hA
  set b := ψ (fun s => q s * z s) with hB
  have hA0 : a < 0 := h x hx
  have e := h _ (Om_add A W x q hx h1 h2 (-a / b) (div_nonneg (by linarith) hc.le))
  have e2 : (fun s => (x s + -a / b * q s) * z s) = (fun s => x s * z s) + (-a / b) • (fun s => q s * z s) := by
    ext s; simp; ring
  rw [e2, map_add, map_smul, smul_eq_mul, ← hA, ← hB, div_mul_cancel₀ _ hc.ne'] at e
  linarith

theorem dir_free (W : ℝ) (hW : 0 < W) (z : A.Sp → ℝ) (ψ : (A.Sp → ℝ) →ₗ[ℝ] ℝ) (h : ∀ x ∈ A.Om W, ψ (fun s => x s * z s) < 0)
    (f : A.Free) : ψ (Pi.single (.inl f) 1) * z (.inl f) ≤ 0 := by
  have := dir_le W hW z ψ h (Pi.single (.inl f) 1) (fun t => by by_cases a : t = .inl f <;> simp [Pi.single_apply, a]) (fun g => by
    rw [Finset.sum_eq_zero (fun c _ => by simp [Pi.single_apply]), mul_zero]
    by_cases a : g = f <;> simp [Pi.single_apply, a])
  rw [fun_eq] at this
  simpa [Pi.single_apply] using this

/-- a complex together with W times its enzyme -/
theorem dir_cpx (W : ℝ) (hW : 0 < W) (z : A.Sp → ℝ) (ψ : (A.Sp → ℝ) →ₗ[ℝ] ℝ) (h : ∀ x ∈ A.Om W, ψ (fun s => x s * z s) < 0)
    (c : A.Cpx) : ψ (Pi.single (.inr c) 1) * z (.inr c) + W * (ψ (Pi.single (.inl (A.enz c)) 1) * z (.inl (A.enz c))) ≤ 0 := by
  have := dir_le W hW z ψ h (Sum.elim (fun f => if f = A.enz c then W else 0) (fun c' => if c' = c then 1 else 0))
    (fun s => by rcases s with s | s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> positivity) (fun f => by
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_ite_eq', mem_filter, mem_univ, true_and]
      by_cases a : A.enz c = f
      · simp [a]
      · simp [a, Ne.symm a])
  rw [fun_eq, Fintype.sum_sum_type] at this
  simp only [Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true] at this
  linarith

/-! ### fluxes with a given tangent vector -/

theorem bal_of (g : A.Re → ℝ) (G : A.Cpx → ℝ) (h0 : ∀ c, g (c, 0) - g (c, 1) = G c) (h2 : ∀ c, g (c, 2) - g (c, 3) = G c)
    (hs : ∀ t i, ∑ e : A.act t i, G ⟨t, i, e⟩ = 0) (s : A.Sp) : ∑ r, A.net.stoich s r * g r = 0 := by
  have h := test_sum A (fun s' => if s' = s then 1 else 0) g
  have e1 : ∑ s', (if s' = s then (1 : ℝ) else 0) * ∑ r, A.net.stoich s' r * g r = ∑ r, A.net.stoich s r * g r := by simp
  rw [e1] at h; rw [h, Fintype.sum_sigma]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have e2 : ∀ (ψ : A.Sp → ℝ) (e : A.act t i), (g (⟨t, i, e⟩, 0) - g (⟨t, i, e⟩, 1)) * (ψ (.inr ⟨t, i, e⟩) - ψ (.inl (A.enz ⟨t, i, e⟩)) - ψ (.inl (A.low ⟨t, i, e⟩))) +
      (g (⟨t, i, e⟩, 2) - g (⟨t, i, e⟩, 3)) * (ψ (.inl (A.enz ⟨t, i, e⟩)) + ψ (.inl (A.high ⟨t, i, e⟩)) - ψ (.inr ⟨t, i, e⟩)) =
      G ⟨t, i, e⟩ * (ψ (.inl (.inr ⟨t, i.succ⟩)) - ψ (.inl (.inr ⟨t, i.castSucc⟩))) := fun ψ e => by
    rw [h0, h2]; unfold Arch.low Arch.high; ring
  rw [Finset.sum_congr rfl (fun e _ => e2 (fun s' => if s' = s then 1 else 0) e), ← Finset.sum_mul, hs, zero_mul]

/-- one-way fluxes of a route with net flux J, exchange g > |J| and the ratio θ -/
theorem route_flux (φ β θ E z z' : ℝ) (hφ : 0 < φ) (hβ : 0 < β) (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ f1 b1 f2 b2 : ℝ, 0 < f1 ∧ 0 < b1 ∧ 0 < f2 ∧ 0 < b2 ∧ f1 * f2 * β = b1 * b2 * φ ∧ f1 - b1 = φ - β ∧ f2 - b2 = φ - β ∧
      f1 * (E + z) - b1 * (E + ((1 - θ) * z + θ * z')) = (φ - β) * E + φ * z - β * z' ∧
      f2 * (E + ((1 - θ) * z + θ * z')) - b2 * (E + z') = (φ - β) * E + φ * z - β * z' := by
  have h1' : 0 < 1 - θ := by linarith
  refine ⟨(1 - θ) * (β / θ + φ / (1 - θ)), β / θ, φ / (1 - θ), θ * (β / θ + φ / (1 - θ)),
    by positivity, by positivity, by positivity, by positivity, by field_simp, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- the kinematic condition is sufficient for the fluxes of a step -/
theorem flux {ι : Type*} [DecidableEq ι] (I : Finset ι) (hI : I.Nonempty) (E : ι → ℝ) (z z' : ℝ) (h : ∀ u v, u < v → (∀ e ∈ I, u ≤ E e ∧ E e ≤ v) → |z' - z| < v - u) :
    ∃ φ β : ι → ℝ, (∀ e, 0 < φ e) ∧ (∀ e, 0 < β e) ∧ ∑ e ∈ I, (φ e - β e) = 0 ∧ ∑ e ∈ I, ((φ e - β e) * E e + φ e * z - β e * z') = 0 := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image I E hI
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image I E hI
  rcases (hmin b hb).eq_or_lt with hab | hab
  · -- all enzymes equal: no net flux
    have hz : z' = z := by
      by_contra hne
      have hp : 0 < |z' - z| := abs_pos.2 (sub_ne_zero.2 hne)
      have := h (E a - |z' - z| / 2) (E a + |z' - z| / 2) (by linarith) (fun e he => ⟨by linarith [hmin e he], by linarith [hmax e he]⟩)
      linarith
    exact ⟨fun _ => 1, fun _ => 1, fun _ => one_pos, fun _ => one_pos, by simp, by simp [hz]⟩
  · have hne : a ≠ b := fun h' => by rw [h'] at hab; exact lt_irrefl _ hab
    set S := E b - E a with hS
    have hSp : 0 < S := by linarith
    set r := (z' - z) / S with hr
    have hr1 : |r| < 1 := by
      rw [hr, abs_div, abs_of_pos hSp, div_lt_one hSp]; exact h _ _ hab (fun e he => ⟨hmin e he, hmax e he⟩)
    have hrs : r * S = z' - z := div_mul_cancel₀ _ hSp.ne'
    -- weights: 1 on a, b and δ elsewhere
    set m : ℝ := (I.card : ℝ) with hm
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    let δ : ℝ := (1 - |r|) / (m + 1)
    have hδ : 0 < δ := div_pos (by linarith) (by linarith)
    let c : ι → ℝ := fun e => if e = a ∨ e = b then 1 else δ
    have hc : ∀ e, 0 < c e := fun e => by simp only [c]; split_ifs <;> [exact one_pos; exact hδ]
    let Φ : ℝ := (∑ e ∈ I, c e) / 2
    have hΦ : Φ ≤ 1 + (1 - |r|) / 2 := by
      have h1 : ∑ e ∈ I, c e ≤ ∑ e ∈ I, ((if e = a then 1 else 0) + (if e = b then 1 else 0) + δ) :=
        Finset.sum_le_sum (fun e _ => by simp only [c]; split_ifs <;> first | (exfalso; tauto) | linarith)
      have h2 : ∑ e ∈ I, (((if e = a then 1 else 0) + (if e = b then 1 else 0) + δ) : ℝ) = 2 + m * δ := by
        simp [Finset.sum_add_distrib, ha, hb, hm]; norm_num
      have h3 : m * δ ≤ 1 - |r| := by
        have : (m + 1) * δ = 1 - |r| := mul_div_cancel₀ _ (by linarith)
        linarith
      simp only [Φ]; linarith
    have hΦ0 : 0 < Φ := by have := Finset.sum_pos (fun e _ => hc e) hI; simp only [Φ]; linarith
    let J : ι → ℝ := fun e => if e = b then Φ * r else if e = a then -(Φ * r) else 0
    have hJ : |Φ * r| < 1 := by
      rw [abs_mul, abs_of_pos hΦ0]
      have := abs_nonneg r
      nlinarith [mul_le_mul_of_nonneg_right hΦ this]
    have hJc : ∀ e, |J e| < c e := fun e => by
      simp only [J, c]
      by_cases h1 : e = b
      · simpa [h1] using hJ
      · by_cases h2 : e = a
        · simpa [h2, hne] using hJ
        · simp [h1, h2]; exact hδ
    have sJ : ∀ F : ι → ℝ, ∑ e ∈ I, J e * F e = Φ * r * (F b - F a) := fun F => by
      have : ∀ e, J e * F e = (if e = b then Φ * r * F e else 0) - (if e = a then Φ * r * F e else 0) := fun e => by
        simp only [J]
        by_cases h1 : e = b
        · have : e ≠ a := fun h' => hne (h'.symm.trans h1)
          simp [h1, Ne.symm hne]
        · by_cases h2 : e = a
          · simp [h2, hne]
          · simp [h1, h2]
      rw [Finset.sum_congr rfl (fun e _ => this e), Finset.sum_sub_distrib]
      simp [ha, hb]; ring
    have s0 : ∑ e ∈ I, J e = 0 := by have := sJ (fun _ => 1); simpa using this
    refine ⟨fun e => (c e + J e) / 2, fun e => (c e - J e) / 2, fun e => ?_, fun e => ?_, ?_, ?_⟩
    · have := abs_lt.1 (hJc e); simp only; linarith [this.1]
    · have := abs_lt.1 (hJc e); simp only; linarith [this.2]
    · rw [← s0]; exact Finset.sum_congr rfl (fun e _ => by ring)
    · have : ∀ e, ((c e + J e) / 2 - (c e - J e) / 2) * E e + (c e + J e) / 2 * z - (c e - J e) / 2 * z' = J e * (E e + (z + z') / 2) - c e * ((z' - z) / 2) := fun e => by ring
      rw [Finset.sum_congr rfl (fun e _ => this e), Finset.sum_sub_distrib, sJ, ← Finset.sum_mul, ← hrs]
      simp only [Φ]; rw [hS]; ring

theorem near (u v e d : ℝ) (h : (u + e) * d < 0) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ((1 - θ) * u + θ * v + e) * d < 0 := by
  have hB := abs_nonneg ((v - u) * d)
  have hD : 0 < -((u + e) * d) + |(v - u) * d| + 1 := by linarith
  refine ⟨-((u + e) * d) / (-((u + e) * d) + |(v - u) * d| + 1), div_pos (by linarith) hD, (div_lt_one hD).2 (by linarith), ?_⟩
  set θ := -((u + e) * d) / (-((u + e) * d) + |(v - u) * d| + 1) with hθ
  have h0 : 0 < θ := div_pos (by linarith) hD
  have e1 : θ * (-((u + e) * d) + |(v - u) * d| + 1) = -((u + e) * d) := div_mul_cancel₀ _ hD.ne'
  have e2 : θ * ((v - u) * d) ≤ θ * |(v - u) * d| := mul_le_mul_of_nonneg_left (le_abs_self _) h0.le
  have e3 : 0 < θ * -((u + e) * d) := mul_pos h0 (by linarith)
  nlinarith

/-- a complex of the step i near one of its two forms -/
theorem near_form (z : A.Free → ℝ) (t : τ) (i : Fin (A.n t)) (k : Fin (A.n t + 1)) (hk : k = i.castSucc ∨ k = i.succ) (e d : ℝ) (h : (z (.inr ⟨t, k⟩) + e) * d < 0) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ((1 - θ) * z (.inr ⟨t, i.castSucc⟩) + θ * z (.inr ⟨t, i.succ⟩) + e) * d < 0 := by
  rcases hk with rfl | rfl
  · exact near _ (z (.inr ⟨t, i.succ⟩)) _ _ h
  · obtain ⟨θ, h1, h2, h3⟩ := near _ (z (.inr ⟨t, i.castSucc⟩)) _ _ h
    exact ⟨1 - θ, by linarith, by linarith, by convert h3 using 2; ring⟩

theorem two_zero (y a b : ℝ) (h1 : y * a ≤ 0) (h2 : y * b ≤ 0) (h : a * b < 0) : y = 0 := by
  rcases mul_neg_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have := nonpos_of_mul_nonpos_left h1 ha
    have := nonneg_of_mul_nonpos_left h2 hb; linarith
  · have := nonpos_of_mul_nonpos_left h2 hb
    have := nonneg_of_mul_nonpos_left h1 ha; linarith

/-- **the general criterion, unsafe side, with given effective fluxes φ (up) and β (down)** -/
theorem unsafe_flux (W : ℝ) (hW : 0 < W) (z : A.Free → ℝ) (φ β : A.Cpx → ℝ) (hφ : ∀ c, 0 < φ c) (hβ : ∀ c, 0 < β c) (sJ : ∀ t i, ∑ e ∈ (A.act t i).attach, (φ ⟨t, i, e⟩ - β ⟨t, i, e⟩) = 0)
    (sz : ∀ t i, ∑ e ∈ (A.act t i).attach, ((φ ⟨t, i, e⟩ - β ⟨t, i, e⟩) * z e.1 + φ ⟨t, i, e⟩ * z (.inr ⟨t, i.castSucc⟩) - β ⟨t, i, e⟩ * z (.inr ⟨t, i.succ⟩)) = 0) (d : τ → A.Free → Prop) (hF : ∀ l, A.Forced W z d l) (hne : ∃ f, z f ≠ 0)
    (W0 : ℝ) (hW0 : 0 < W0) (hsafe : A.Safe (1 / W0)) :
    ∃ (k : A.Re → ℝ) (x : A.Sp → ℝ), A.net.PosSteadyState k x ∧ x ∈ A.Om W ∧ (-1 : ℝ) ^ A.net.rank * er (A.net.jac k x) A.net.rank < 0 ∧
      ∀ c, A.net.rate k x (c, 0) - A.net.rate k x (c, 1) = φ c - β c ∧ A.net.rate k x (c, 0) * A.net.rate k x (c, 2) * β c = A.net.rate k x (c, 1) * A.net.rate k x (c, 3) * φ c := by
  classical
  -- the position of the critical complexes
  have hpos : ∀ t (i : Fin (A.n t)) (e : A.Free), ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      (d t e → (∃ k k' : Fin (A.n t + 1), (k = i.castSucc ∨ k = i.succ) ∧ (z (.inr ⟨t, k⟩) + z e) * z (.inr ⟨t, k'⟩) < 0) →
        ∃ k' : Fin (A.n t + 1), ((1 - θ) * z (.inr ⟨t, i.castSucc⟩) + θ * z (.inr ⟨t, i.succ⟩) + z e) * z (.inr ⟨t, k'⟩) < 0) ∧
      (¬ d t e → (∃ k : Fin (A.n t + 1), (k = i.castSucc ∨ k = i.succ) ∧ (z (.inr ⟨t, k⟩) + (W + 1) * z e) * z e < 0) →
        ((1 - θ) * z (.inr ⟨t, i.castSucc⟩) + θ * z (.inr ⟨t, i.succ⟩) + (W + 1) * z e) * z e < 0) := by
    intro t i e
    by_cases hd : d t e
    · by_cases h : ∃ k k' : Fin (A.n t + 1), (k = i.castSucc ∨ k = i.succ) ∧ (z (.inr ⟨t, k⟩) + z e) * z (.inr ⟨t, k'⟩) < 0
      · obtain ⟨k, k', hk, h⟩ := h
        obtain ⟨θ, h1, h2, h3⟩ := near_form z t i k hk _ _ h
        exact ⟨θ, h1, h2, fun _ _ => ⟨k', h3⟩, fun h' => absurd hd h'⟩
      · exact ⟨1 / 2, by norm_num, by norm_num, fun _ h' => absurd h' h, fun h' => absurd hd h'⟩
    · by_cases h : ∃ k : Fin (A.n t + 1), (k = i.castSucc ∨ k = i.succ) ∧ (z (.inr ⟨t, k⟩) + (W + 1) * z e) * z e < 0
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
  have hex : ∃ x ∈ A.Om W, (fun s => x s * Z s) ∈ A.Rg := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ψ, hR, hneg⟩ := separate Z A.Rg (A.Om W) (Om_convex A W) (Om_open A W) hcon
    let Y : ε ⊕ τ → ℝ := Sum.elim (fun e => ψ (Pi.single (.inl (.inl e)) 1)) (fun t => ψ (Pi.single (.inl (.inr ⟨t, 0⟩)) 1))
    have hY : ∀ f : A.Free, ψ (Pi.single (.inl f) 1) = Y (A.lw f) := by
      rintro (e | ⟨t, k⟩)
      · rfl
      · exact ann_forms ψ hR t k
    have fF : ∀ f : A.Free, Y (A.lw f) * z f ≤ 0 := fun f => by have := dir_free W hW Z ψ hneg f; rwa [hY] at this
    have fC : ∀ c : A.Cpx, (Y (A.lw (A.enz c)) + Y (.inr c.1)) * (z (A.enz c) + ((1 - θ c) * z (A.low c) + θ c * z (A.high c))) + W * (Y (A.lw (A.enz c)) * z (A.enz c)) ≤ 0 := fun c => by
      have h := dir_cpx W hW Z ψ hneg c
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
    obtain ⟨x, hx⟩ := Om_nonempty A W hW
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
  obtain ⟨x, hxO, hxp, hxn⟩ := exists_negative A.net w x1 st1 (A.Om W) (Om_open A W) x0 hx0 hx0.1 Z y0 hz1
    (fun s => (congrFun hy0 s).symm) ⟨.inl f, hf⟩
  obtain ⟨k, hk, hr⟩ := hrate x hxp
  exact ⟨k, x, ⟨hk, hxp, by rw [hr]; exact hws⟩, hxO, by rw [jac_eq, hr]; exact hxn, fun c => by rw [hr]; exact ⟨s1 c, rt c⟩⟩

/-- **the general criterion, unsafe side** -/
theorem unsafe_of (W : ℝ) (hW : 0 < W) (z : A.Free → ℝ) (hz : A.Kin z) (d : τ → A.Free → Prop) (hF : ∀ l, A.Forced W z d l) (hne : ∃ f, z f ≠ 0)
    (W0 : ℝ) (hW0 : 0 < W0) (hsafe : A.Safe (1 / W0)) :
    ∃ (k : A.Re → ℝ) (x : A.Sp → ℝ), A.net.PosSteadyState k x ∧ x ∈ A.Om W ∧ (-1 : ℝ) ^ A.net.rank * er (A.net.jac k x) A.net.rank < 0 := by
  have hflux := fun t (i : Fin (A.n t)) => flux (A.act t i).attach (Finset.attach_nonempty_iff.2 (A.hact t i)) (fun e => z e.1) (z (.inr ⟨t, i.castSucc⟩)) (z (.inr ⟨t, i.succ⟩))
    (fun u v huv h => hz t i u v huv (fun e he => h ⟨e, he⟩ (mem_attach _ _)))
  choose φ β hφ hβ sJ sz using hflux
  obtain ⟨k, x, a, b, c, _⟩ := unsafe_flux W hW z (fun c => φ c.1 c.2.1 c.2.2) (fun c => β c.1 c.2.1 c.2.2) (fun _ => hφ _ _ _) (fun _ => hβ _ _ _) sJ sz d hF hne W0 hW0 hsafe
  exact ⟨k, x, a, b, c⟩

/-- the state of `unsafe_flux` in the words of `Exact` -/
theorem unstable_state {W lam : ℝ} (hlam : 1 < W * lam) (hl : 0 < lam) {k : A.Re → ℝ} {x : A.Sp → ℝ} (b : x ∈ A.Om W) (c : (-1 : ℝ) ^ A.net.rank * er (A.net.jac k x) A.net.rank < 0) :
    A.LoadLE x lam ∧ ∃ μ : ℝ, 0 < μ ∧ ∃ v : A.Sp → ℝ, v ≠ 0 ∧ (A.net.jac k x).mulVec v = μ • v := by
  refine ⟨fun f => ?_, ?_⟩
  · have b1 := b.2 f
    have b2 : 0 ≤ ∑ c with A.enz c = f, x (.inr c) := Finset.sum_nonneg (fun s _ => (b.1 _).le)
    unfold loading Arch.cat
    rw [Finset.sum_image (fun a _ b _ h => by injection h), div_le_iff₀ (b.1 _)]
    nlinarith [mul_le_mul_of_nonneg_left b1.le hl.le, mul_le_mul_of_nonneg_right hlam.le b2]
  · rw [jac_eq] at c ⊢
    exact unstable_of_neg A.net _ x c

/-- **the criterion for an exact threshold** -/
theorem exact_of (Ws : ℝ) (hWs : 0 < Ws) (hsafe : A.Safe (1 / Ws))
    (hun : ∀ W, 0 < W → W < Ws → ∃ (z : A.Free → ℝ) (d : τ → A.Free → Prop), A.Kin z ∧ (∀ l, A.Forced W z d l) ∧ ∃ f, z f ≠ 0) : A.Exact Ws := by
  refine ⟨hWs, hsafe, fun lam hlam => ?_⟩
  have hl : 0 < lam := (one_div_pos.2 hWs).trans hlam
  obtain ⟨W, w1, w2⟩ := exists_between ((one_div_lt hWs hl).1 hlam)
  have hW : 0 < W := (one_div_pos.2 hl).trans w1
  obtain ⟨z, d, h1, h2, h3⟩ := hun W hW w2
  obtain ⟨k, x, a, b, c⟩ := unsafe_of W hW z h1 d h2 h3 Ws hWs hsafe
  exact ⟨k, x, a, unstable_state (by rwa [div_lt_iff₀ hl] at w1) hl b c⟩
end EL.Gen
