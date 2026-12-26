/-
  Phase 45: **a tangent vector of straight tiers gives a state with the wrong sign** (`unsafe_of_data`).

  The data: zK = 1, zP = -p, and on each tier t the forms on a straight line from l t (form 0) to h t (the top form).  The
  hypotheses are strict inequalities between these numbers.  The fluxes that realize such a tangent vector are explicit, and a
  state x with loading < 1/W and x z in the range of S exists by a separation argument: a functional that forbids it is
  determined by one number per conservation law, and the inequalities force these numbers to be 0 one after the other.
-/
import EnzymeLoadingLean.SignFlip
import EnzymeLoadingLean.SafeSide

set_option Elab.async false
set_option linter.unusedSimpArgs false

namespace EL.Cascade
open Finset EL.Network EL.Propag

section
variable {T : ℕ} {n : ℕ → ℕ}

/-- the open convex cone of the states with every loading < 1/W -/
def Om (T : ℕ) (n : ℕ → ℕ) (W : ℝ) : Set (Species T n → ℝ) :=
  {x | (∀ s, 0 < x s) ∧ ∀ E ∈ enzymes T n, W * ∑ s ∈ (univ.filter (fun c => enz c = E)).image .C, x s < x E}

theorem Om_open (W : ℝ) : IsOpen (Om T n W) := by
  have e : Om T n W = (⋂ s, {x | 0 < x s}) ∩ ⋂ E : enzymes T n, {x | W * ∑ s ∈ (univ.filter (fun c => enz c = E.1)).image .C, x s < x E.1} := by
    ext x; simp [Om]
  rw [e]
  refine (isOpen_iInter_of_finite (fun s => isOpen_lt continuous_const (continuous_apply s))).inter
    (isOpen_iInter_of_finite (fun E => isOpen_lt ?_ (continuous_apply _)))
  exact continuous_const.mul (continuous_finsetSum _ (fun s _ => continuous_apply s))

/-- directions in which the cone is unbounded -/
theorem Om_add (W : ℝ) (x q : Species T n → ℝ) (hx : x ∈ Om T n W) (h1 : ∀ s, 0 ≤ q s)
    (h2 : ∀ E ∈ enzymes T n, W * ∑ s ∈ (univ.filter (fun c => enz c = E)).image .C, q s ≤ q E) (t : ℝ) (ht : 0 ≤ t) :
    (fun s => x s + t * q s) ∈ Om T n W := by
  refine ⟨fun s => by have := hx.1 s; have := mul_nonneg ht (h1 s); linarith, fun E hE => ?_⟩
  have a := hx.2 E hE; have b := mul_le_mul_of_nonneg_left (h2 E hE) ht
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; nlinarith

theorem Om_convex (W : ℝ) : Convex ℝ (Om T n W) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun s => ?_, fun E hE => ?_⟩
  · have h1 := hx.1 s; have h2 := hy.1 s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with h | h
    · subst h; have : b = 1 := by linarith
      subst this; simpa using h2
    · have := mul_pos h h1; have := mul_nonneg hb h2.le; linarith
  · have h1 := hx.2 E hE; have h2 := hy.2 E hE
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rcases ha.eq_or_lt with h | h
    · subst h; have : b = 1 := by linarith
      subst this; simpa using h2
    · have a1 := mul_lt_mul_of_pos_left h1 h; have a2 := mul_le_mul_of_nonneg_left h2.le hb; nlinarith

theorem Om_nonempty (W : ℝ) (hW : 0 < W) : ∃ x, x ∈ Om T n W := by
  let N : ℝ := Fintype.card (cset T n)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let x : Species T n → ℝ := fun s => match s with | .K => W * N + 1 | .P => W * N + 1 | .F _ => W * N + 1 | .C _ => 1
  refine ⟨x, fun s => by cases s <;> simp only [x] <;> positivity, fun E hE => ?_⟩
  have hE1 : x E = W * N + 1 := by
    cases E with
    | C c => simp [enzymes] at hE
    | _ => rfl
  rw [hE1, load_sum]
  have h1 : ∑ c : cset T n, (if enz c = E then x (.C c) else 0) ≤ ∑ _c : cset T n, (1 : ℝ) :=
    Finset.sum_le_sum (fun c _ => by split_ifs <;> simp [x])
  have h2 : ∑ _c : cset T n, (1 : ℝ) = N := by simp [N]
  rw [h2] at h1
  have := mul_le_mul_of_nonneg_left h1 hW.le; linarith

/-! ### functionals that vanish on the range of S -/

/-- the range of S -/
noncomputable def Rg (T : ℕ) (n : ℕ → ℕ) : Submodule ℝ (Species T n → ℝ) := LinearMap.range (Matrix.mulVecLin (net T n).stoich)

theorem fun_eq (ψ : (Species T n → ℝ) →ₗ[ℝ] ℝ) (v : Species T n → ℝ) : ψ v = ∑ s, ψ (Pi.single s 1) * v s := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [show (Pi.single s (v s) : Species T n → ℝ) = v s • Pi.single s 1 by rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]

theorem ann (ψ : (Species T n → ℝ) →ₗ[ℝ] ℝ) (h : ∀ v ∈ Rg T n, ψ v = 0) (c : cset T n) :
    ψ (Pi.single (.C c) 1) = ψ (Pi.single (enz c) 1) + ψ (Pi.single (lowF c) 1) ∧
      ψ (Pi.single (.C c) 1) = ψ (Pi.single (enz c) 1) + ψ (Pi.single (highF c) 1) := by
  have key : ∀ r : Reaction T n, ((rhs r).map (fun s => ψ (Pi.single s 1))).sum - ((lhs r).map (fun s => ψ (Pi.single s 1))).sum = 0 := by
    intro r
    rw [← test, ← fun_eq ψ (fun s => (net T n).stoich s r)]
    exact h _ ⟨Pi.single r 1, by ext s; simp⟩
  have h0 := key (c, 0); have h2 := key (c, 2)
  simp [lhs, rhs] at h0 h2
  exact ⟨by linarith, by linarith⟩

/-- such a functional has one value on the forms of a tier -/
theorem ann_forms (ψ : (Species T n → ℝ) →ₗ[ℝ] ℝ) (h : ∀ v ∈ Rg T n, ψ v = 0) (t : ℕ) (ht : t < T) :
    ∃ y, ∀ k (hk : k ≤ n t), ψ (Pi.single (.F ⟨⟨t, k⟩, mem_fset.2 ⟨ht, hk⟩⟩) 1) = y := by
  refine ⟨ψ (Pi.single (.F ⟨⟨t, 0⟩, mem_fset.2 ⟨ht, Nat.zero_le _⟩⟩) 1), fun k => ?_⟩
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [← ih (by omega)]
    obtain ⟨a, b⟩ := ann ψ h ⟨⟨t, k, 1⟩, mem_cset.2 ⟨ht, by omega, by norm_num, by norm_num⟩⟩
    have := a.symm.trans b
    exact (add_left_cancel this).symm

/-- a functional negative on z ∘ Ω is ≤ 0 on the unbounded directions -/
theorem dir_le (W : ℝ) (hW : 0 < W) (z : Species T n → ℝ) (ψ : (Species T n → ℝ) →ₗ[ℝ] ℝ) (h : ∀ x ∈ Om T n W, ψ (fun s => x s * z s) < 0)
    (q : Species T n → ℝ) (h1 : ∀ s, 0 ≤ q s)
    (h2 : ∀ E ∈ enzymes T n, W * ∑ s ∈ (univ.filter (fun c => enz c = E)).image .C, q s ≤ q E) : ψ (fun s => q s * z s) ≤ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx⟩ := Om_nonempty (T := T) (n := n) W hW
  set A := ψ (fun s => x s * z s) with hA
  set B := ψ (fun s => q s * z s) with hB
  have hA0 : A < 0 := h x hx
  have e := h _ (Om_add W x q hx h1 h2 (-A / B) (div_nonneg (by linarith) hc.le))
  have e2 : (fun s => (x s + -A / B * q s) * z s) = (fun s => x s * z s) + (-A / B) • (fun s => q s * z s) := by
    ext s; simp; ring
  rw [e2, map_add, map_smul, smul_eq_mul, ← hA, ← hB, div_mul_cancel₀ _ hc.ne'] at e
  linarith

/-- free species -/
theorem dir_free (W : ℝ) (hW : 0 < W) (z : Species T n → ℝ) (ψ : (Species T n → ℝ) →ₗ[ℝ] ℝ) (h : ∀ x ∈ Om T n W, ψ (fun s => x s * z s) < 0)
    (s : Species T n) (hs : ∀ c, s ≠ .C c) : ψ (Pi.single s 1) * z s ≤ 0 := by
  have := dir_le W hW z ψ h (Pi.single s 1) (fun t => by by_cases a : t = s <;> simp [Pi.single_apply, a]) (fun E _ => by
    rw [load_sum, Finset.sum_eq_zero (fun c _ => by rw [Pi.single_apply, ite_eq_right (hs c).symm, ite_self]), mul_zero]
    by_cases a : E = s <;> simp [Pi.single_apply, a])
  rw [fun_eq] at this
  simpa [Pi.single_apply] using this
/-- a complex together with W times its enzyme -/
theorem dir_cpx (W : ℝ) (hW : 0 < W) (z : Species T n → ℝ) (ψ : (Species T n → ℝ) →ₗ[ℝ] ℝ) (h : ∀ x ∈ Om T n W, ψ (fun s => x s * z s) < 0)
    (c : cset T n) : ψ (Pi.single (.C c) 1) * z (.C c) + W * (ψ (Pi.single (enz c) 1) * z (enz c)) ≤ 0 := by
  have hne : ∀ c' : cset T n, enz c ≠ .C c' := fun c' => by unfold enz; split_ifs <;> simp
  have := dir_le W hW z ψ h (fun s => (if s = .C c then 1 else 0) + W * (if s = enz c then 1 else 0))
    (fun s => by split_ifs <;> positivity) (fun E hE => by
      have hE1 : E ≠ .C c := by rintro rfl; simp [enzymes] at hE
      rw [load_sum, Finset.sum_eq_single c (fun c' _ hc => by simp [hc, (hne c').symm]) (fun h => absurd (mem_univ _) h)]
      by_cases a : enz c = E
      · simp [a, hE1.symm]; try (split_ifs <;> norm_num)
      · simp [a, hE1, Ne.symm a, Ne.symm (Ne.symm a)]; try (split_ifs <;> norm_num))
  rw [fun_eq] at this
  simp only [add_mul, mul_add, Finset.sum_add_distrib] at this
  have e1 : ∑ s, ψ (Pi.single s 1) * ((if s = Species.C c then 1 else 0) * z s) = ψ (Pi.single (.C c) 1) * z (.C c) := by simp
  have e2 : ∑ s, ψ (Pi.single s 1) * (W * (if s = enz c then 1 else 0) * z s) = W * (ψ (Pi.single (enz c) 1) * z (enz c)) := by
    rw [Finset.sum_eq_single (enz c)] <;> simp +contextual; ring
  linarith

/-! ### fluxes with a given tangent vector -/

/-- a combination of reactions with the same net amount G in the two steps of every complex, balanced on every rung -/
theorem bal_of (g : Reaction T n → ℝ) (G : ℕ → ℕ → ℕ → ℝ) (h0 : ∀ c : cset T n, g (c, 0) - g (c, 1) = G c.1.1 c.1.2.1 c.1.2.2)
    (h2 : ∀ c : cset T n, g (c, 2) - g (c, 3) = G c.1.1 c.1.2.1 c.1.2.2)
    (hs : ∀ t < T, ∀ i < n t, (if t = 0 then 0 else G t i 0) + G t i 1 + G t i 2 = 0) (s : Species T n) :
    ∑ r, (net T n).stoich s r * g r = 0 := by
  have h := test_sum (fun s' => if s' = s then 1 else 0) g
  have e1 : ∑ s', (if s' = s then (1 : ℝ) else 0) * ∑ r, (net T n).stoich s' r * g r = ∑ r, (net T n).stoich s r * g r := by simp
  rw [e1] at h; rw [h]
  let ψ : Species T n → ℝ := fun s' => if s' = s then 1 else 0
  have e2 : ∀ c : cset T n, (g (c, 0) - g (c, 1)) * (ψ (.C c) - ψ (enz c) - ψ (lowF c)) + (g (c, 2) - g (c, 3)) * (ψ (enz c) + ψ (highF c) - ψ (.C c)) =
      (fun t i r => G t i r * (atF 0 ψ t (i + 1) - atF 0 ψ t i)) c.1.1 c.1.2.1 c.1.2.2 := by
    intro c; rw [h0, h2, low_eq 0 ψ, high_eq 0 ψ]; ring
  rw [Finset.sum_congr rfl (fun c _ => e2 c), sum_cpx (fun t i r => G t i r * (atF 0 ψ t (i + 1) - atF 0 ψ t i))]
  refine Finset.sum_eq_zero (fun t ht => Finset.sum_eq_zero (fun i hi => ?_))
  have := hs t (mem_range.1 ht) i (mem_range.1 hi)
  split_ifs at this ⊢ <;> linear_combination this * (atF 0 ψ t (i + 1) - atF 0 ψ t i)

/-- one-way fluxes of a route with net flux J, exchange g > |J| and the ratio θ -/
theorem route_flux (J g θ E z z' : ℝ) (hg : |J| < g) (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ f1 b1 f2 b2 : ℝ, 0 < f1 ∧ 0 < b1 ∧ 0 < f2 ∧ 0 < b2 ∧ f1 - b1 = J ∧ f2 - b2 = J ∧
      f1 * (E + z) - b1 * (E + ((1 - θ) * z + θ * z')) = J * E + (g + J) / 2 * z - (g - J) / 2 * z' ∧
      f2 * (E + ((1 - θ) * z + θ * z')) - b2 * (E + z') = J * E + (g + J) / 2 * z - (g - J) / 2 * z' := by
  obtain ⟨a1, a2⟩ := abs_lt.1 hg
  have h1' : 0 < 1 - θ := by linarith
  have hb : 0 < (g - J) / 2 / θ := by have : 0 < g - J := by linarith
                                      positivity
  have hf : 0 < (g + J) / 2 / (1 - θ) := by have : 0 < g + J := by linarith
                                            positivity
  refine ⟨(1 - θ) * ((g - J) / 2 / θ + (g + J) / 2 / (1 - θ)), (g - J) / 2 / θ, (g + J) / 2 / (1 - θ),
    θ * ((g - J) / 2 / θ + (g + J) / 2 / (1 - θ)), by positivity, hb, hf, by positivity, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem hex_sum (a b : ℝ) (ha : |a| < 1) (hb : |b| < 1) (hab : |a + b| < 1) : |a| + |b| + |-a - b| < 2 := by
  obtain ⟨a1, a2⟩ := abs_lt.1 ha; obtain ⟨b1, b2⟩ := abs_lt.1 hb; obtain ⟨c1, c2⟩ := abs_lt.1 hab
  rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases b with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rcases abs_cases (-a - b) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rw [h1, h2, h3] <;> linarith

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

theorem two_zero (y a b : ℝ) (h1 : y * a ≤ 0) (h2 : y * b ≤ 0) (h : a * b < 0) : y = 0 := by
  rcases mul_neg_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have := nonpos_of_mul_nonpos_left h1 ha
    have := nonneg_of_mul_nonpos_left h2 hb; linarith
  · have := nonpos_of_mul_nonpos_left h2 hb
    have := nonneg_of_mul_nonpos_left h1 ha; linarith
end

/-- **a straight tangent vector gives a state with loading < 1/W and the wrong sign** -/
theorem unsafe_of_data (L : ℕ) (hL : 2 ≤ L) (n : ℕ → ℕ) (hn : ∀ u, 1 ≤ n u) (W p : ℝ) (hW : 0 < W)
    (l h c0 c1 : ℕ → ℝ) (hc0 : ∀ t ≤ L, |c0 t| < 1) (hc1 : ∀ t ≤ L, |c1 t| < 1) (hc2 : ∀ t ≤ L, |c0 t + c1 t| < 1) (h00 : c0 0 = 0)
    (hstep : ∀ t ≤ L, h t - l t = n t * (c0 t * (h (t - 1) + p) + c1 t * (1 + p)))
    (i : ℕ) (hi : i ≤ L) (hroot : l i * h i < 0)
    (b : ℕ → Prop) [DecidablePred b] (hb0 : b 0) (hbi : ∀ t, i < t → ¬ b t)
    (hchain : ∀ t ≤ L, t ≠ i → (l t + if b t then 1 else h (t - 1)) * h t < 0)
    (hK : h L + (W + 1) < 0) (m : ℕ) (hm : m ≤ L) (hP : (W + 1) * p < h m) (hp : 0 < p) :
    ∃ (k : Reaction (L + 1) n → ℝ) (x : Species (L + 1) n → ℝ), (net (L + 1) n).PosSteadyState k x ∧ x ∈ Om (L + 1) n W ∧
      (-1 : ℝ) ^ (net (L + 1) n).rank * er ((net (L + 1) n).jac k x) (net (L + 1) n).rank < 0 := by
  have ct : ∀ c : cset (L + 1) n, c.1.1 ≤ L := fun c => Nat.lt_succ_iff.1 (mem_cset.1 c.2).1
  have hnR : ∀ t, (0 : ℝ) < n t := fun t => by exact_mod_cast hn t
  let zf : ℕ → ℕ → ℝ := fun t k => l t + k * ((h t - l t) / n t)
  have zf0 : ∀ t, zf t 0 = l t := fun t => by simp [zf]
  have zfn : ∀ t, zf t (n t) = h t := fun t => by
    have := (hnR t).ne'
    simp only [zf]; field_simp; ring
  let e : ℕ → ℕ → ℝ := fun t r => zE n zf 1 (-p) t r
  have he0 : ∀ t, e t 0 = h (t - 1) := fun t => by simp only [e, zE, ite_true]; exact zfn _
  have he1 : ∀ t, e t 1 = 1 := fun t => by simp [e, zE]
  have he2 : ∀ t, e t 2 = -p := fun t => by simp [e, zE]
  let J : ℕ → ℕ → ℝ := fun t r => if r = 0 then c0 t else if r = 1 then c1 t else -c0 t - c1 t
  let hi' : ℕ → ℕ → Prop := fun t r => r = 2 ∨ (t = L ∧ r = 1)
  -- the ratios
  have hθ : ∀ t i r, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      (¬ hi' t r → i = 0 → (l t + e t r) * h t < 0 → ((1 - θ) * zf t i + θ * zf t (i + 1) + e t r) * h t < 0) ∧
      (hi' t r → i + 1 = n t → (h t + (W + 1) * e t r) * e t r < 0 → ((1 - θ) * zf t i + θ * zf t (i + 1) + (W + 1) * e t r) * e t r < 0) := by
    intro t i r
    by_cases a : hi' t r
    · by_cases a2 : i + 1 = n t ∧ (h t + (W + 1) * e t r) * e t r < 0
      · obtain ⟨θ, h1, h2, h3⟩ := near (h t) (zf t i) ((W + 1) * e t r) (e t r) a2.2
        refine ⟨1 - θ, by linarith, by linarith, fun h => absurd a h, fun _ _ _ => ?_⟩
        rw [a2.1, zfn]; convert h3 using 2; ring
      · exact ⟨1 / 2, by norm_num, by norm_num, fun h => absurd a h, fun _ h1 h2 => absurd ⟨h1, h2⟩ a2⟩
    · by_cases a2 : i = 0 ∧ (l t + e t r) * h t < 0
      · obtain ⟨θ, h1, h2, h3⟩ := near (l t) (zf t (i + 1)) (e t r) (h t) a2.2
        refine ⟨θ, h1, h2, fun _ _ _ => ?_, fun h => absurd h a⟩
        rw [show zf t i = l t by rw [a2.1, zf0]]; exact h3
      · exact ⟨1 / 2, by norm_num, by norm_num, fun _ h1 h2 => absurd ⟨h1, h2⟩ a2, fun h => absurd h a⟩
  choose θ hθ0 hθ1 hθl hθh using hθ
  let σ : ℕ → ℝ := fun t => if t = 0 then (2 - |c1 t| - |-c0 t - c1 t|) / 2 else (2 - |c0 t| - |c1 t| - |-c0 t - c1 t|) / 3
  have hσ : ∀ t ≤ L, 0 < σ t := by
    intro t ht
    have := hex_sum _ _ (hc0 t ht) (hc1 t ht) (hc2 t ht)
    have := abs_nonneg (c0 t)
    simp only [σ]; split_ifs <;> linarith
  have hfl : ∀ c : cset (L + 1) n, ∃ f1 b1 f2 b2 : ℝ, 0 < f1 ∧ 0 < b1 ∧ 0 < f2 ∧ 0 < b2 ∧ f1 - b1 = J c.1.1 c.1.2.2 ∧ f2 - b2 = J c.1.1 c.1.2.2 ∧ _ ∧ _ :=
    fun c => route_flux (J c.1.1 c.1.2.2) (|J c.1.1 c.1.2.2| + σ c.1.1) (θ c.1.1 c.1.2.1 c.1.2.2) (e c.1.1 c.1.2.2) (zf c.1.1 c.1.2.1) (zf c.1.1 (c.1.2.1 + 1))
      (by have := hσ c.1.1 (ct c); linarith) (hθ0 _ _ _) (hθ1 _ _ _)
  choose f1 b1 f2 b2 p1 q1 p2 q2 s1 s2 t1 t2 using hfl
  let w : Reaction (L + 1) n → ℝ := fun r => ![f1 r.1, b1 r.1, f2 r.1, b2 r.1] r.2
  have hw : ∀ r, 0 < w r := by
    rintro ⟨c, j⟩
    fin_cases j
    · exact p1 c
    · exact q1 c
    · exact p2 c
    · exact q2 c
  let z : Species (L + 1) n → ℝ := mk 1 (-p) zf (fun t i r => e t r + ((1 - θ t i r) * zf t i + θ t i r * zf t (i + 1)))
  have hws : ∀ s, ∑ r, (net (L + 1) n).stoich s r * w r = 0 := by
    refine bal_of w (fun t _ r => J t r) (fun c => s1 c) (fun c => s2 c) (fun t _ i _ => ?_)
    by_cases a : t = 0
    · subst a; simp [J, h00]
    · simp [J, a]
  have hstep' : ∀ t ≤ L, ∀ i, zf t (i + 1) - zf t i = c0 t * (h (t - 1) + p) + c1 t * (1 + p) := by
    intro t ht i
    have := (hnR t).ne'
    simp only [zf]; rw [hstep t ht]; push_cast; field_simp; ring
  have hz1 : ∀ s, ∑ r, (net (L + 1) n).stoich s r * (w r * ∑ t, ((net (L + 1) n).reactant r t : ℝ) * z t) = 0 := by
    have hgv : ∀ r, w r * ∑ t, ((net (L + 1) n).reactant r t : ℝ) * z t = w r * ((lhs r).map z).sum := by
      intro r; rw [← sum_count]; congr 1
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    simp only [hgv]
    have ez : ∀ c : cset (L + 1) n, z (enz c) = e c.1.1 c.1.2.2 := fun c => mk_enz _ _ _ _ c
    refine bal_of _ (fun t i r => J t r * e t r + (|J t r| + σ t + J t r) / 2 * zf t i - (|J t r| + σ t - J t r) / 2 * zf t (i + 1)) (fun c => ?_) (fun c => ?_) (fun t ht i hi => ?_)
    · rw [← t1 c]; simp [lhs, ez, w]; rfl
    · rw [← t2 c]; simp [lhs, ez, w]; rfl
    · have hs := hstep' t (by omega) i
      simp only [he0, he1, he2]
      by_cases a : t = 0
      · subst a
        simp only [J, σ, h00] at hs ⊢
        norm_num
        linear_combination -hs
      · simp only [J, σ, a, ite_false, ite_true]
        norm_num
        linear_combination -hs
  -- a state in the cone
  have hex : ∃ x ∈ Om (L + 1) n W, (fun s => x s * z s) ∈ Rg (L + 1) n := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ψ, hR, hneg⟩ := separate z (Rg (L + 1) n) (Om (L + 1) n W) (Om_convex W) (Om_open W) hcon
    have hy : ∀ t, ∃ y, ∀ (ht : t < L + 1) k (hk : k ≤ n t), ψ (Pi.single (.F ⟨⟨t, k⟩, mem_fset.2 ⟨ht, hk⟩⟩) 1) = y := by
      intro t
      by_cases ht : t < L + 1
      · obtain ⟨y, hy⟩ := ann_forms ψ hR t ht; exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose y hy using hy
    have fF : ∀ t ≤ L, ∀ k ≤ n t, y t * zf t k ≤ 0 := by
      intro t ht k hk
      have := dir_free W hW z ψ hneg (.F ⟨⟨t, k⟩, mem_fset.2 ⟨by omega, hk⟩⟩) (fun c => by simp)
      rwa [hy t (by omega) k hk] at this
    have fl : ∀ t ≤ L, y t * l t ≤ 0 := fun t ht => by have := fF t ht 0 (by omega); rwa [zf0] at this
    have fh : ∀ t ≤ L, y t * h t ≤ 0 := fun t ht => by have := fF t ht (n t) le_rfl; rwa [zfn] at this
    have fK : ψ (Pi.single .K 1) ≤ 0 := by
      have := dir_free W hW z ψ hneg .K (fun c => by simp)
      simpa [z, mk] using this
    have fP : 0 ≤ ψ (Pi.single .P 1) := by
      have := dir_free W hW z ψ hneg .P (fun c => by simp)
      have e3 : z .P = -p := rfl
      rw [e3] at this; nlinarith
    let ye : ℕ → ℕ → ℝ := fun t r => if r = 0 then y (t - 1) else if r = 1 then ψ (Pi.single .K 1) else ψ (Pi.single .P 1)
    have yenz : ∀ c : cset (L + 1) n, ψ (Pi.single (enz c) 1) = ye c.1.1 c.1.2.2 := by
      intro c
      unfold enz; simp only [ye]; split_ifs
      · exact hy (c.1.1 - 1) (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (ct c))) _ le_rfl
      · rfl
      · rfl
    have fC : ∀ t i r, (⟨t, i, r⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ cset (L + 1) n →
        (ye t r + y t) * (e t r + ((1 - θ t i r) * zf t i + θ t i r * zf t (i + 1))) + W * (ye t r * e t r) ≤ 0 := by
      intro t i r hc
      have h1 := dir_cpx W hW z ψ hneg ⟨⟨t, i, r⟩, hc⟩
      obtain ⟨a, b, -⟩ := mem_cset.1 hc
      rw [(ann ψ hR ⟨⟨t, i, r⟩, hc⟩).1, yenz] at h1
      have h2 : ψ (Pi.single (lowF ⟨⟨t, i, r⟩, hc⟩) 1) = y t := hy t a i b.le
      have h3 : z (enz ⟨⟨t, i, r⟩, hc⟩) = e t r := mk_enz _ _ _ _ _
      rw [h2, h3] at h1; exact h1
    have low : ∀ t ≤ L, t ≠ i → ∀ r, ¬ hi' t r → r < 3 → (t = 0 → r ≠ 0) → e t r = (if b t then 1 else h (t - 1)) → ye t r = 0 → y t = 0 := by
      intro t ht hti r hr hr3 hr0 hE hye
      have h1 := fC t 0 r (mem_cset.2 ⟨by omega, hn t, hr3, hr0⟩)
      have h2 := hθl t 0 r hr rfl (by rw [hE]; exact hchain t ht hti)
      rw [hye] at h1
      refine two_zero _ _ _ ?_ (fh t ht) h2
      linarith
    have yi : y i = 0 := two_zero _ _ _ (fl i hi) (fh i hi) hroot
    have yup : ∀ t, i ≤ t → t ≤ L → y t = 0 := by
      intro t hit
      induction t, hit using Nat.le_induction with
      | base => intro _; exact yi
      | succ t hit ih =>
        intro ht
        refine low (t + 1) ht (by omega) 0 (by simp [hi']) (by norm_num) (by omega) (by rw [he0, ite_eq_right (hbi _ (by omega))]) ?_
        simp only [ye, ite_true]; exact ih (by omega)
    have yL : y L = 0 := yup L hi le_rfl
    have yK : ψ (Pi.single .K 1) = 0 := by
      have hn1 := hn L
      have h1 := fC L (n L - 1) 1 (mem_cset.2 ⟨by omega, by omega, by norm_num, by omega⟩)
      have h2 := hθh L (n L - 1) 1 (Or.inr ⟨rfl, rfl⟩) (by omega) (by rw [he1]; linarith)
      simp only [he1, ye, yL] at h1 h2
      norm_num at h1 h2
      nlinarith
    have yall : ∀ t ≤ L, y t = 0 := by
      intro t
      induction t with
      | zero =>
        intro _
        by_cases a : 0 = i
        · rw [a]; exact yi
        · refine low 0 (by omega) a 1 ?_ (by norm_num) (by norm_num) (by rw [he1, ite_eq_left hb0]) ?_
          · simp only [hi']; omega
          · simp only [ye]; norm_num; exact yK
      | succ t ih =>
        intro ht
        by_cases a : i ≤ t + 1
        · exact yup _ a ht
        · by_cases hbt : b (t + 1)
          · refine low (t + 1) ht (by omega) 1 ?_ (by norm_num) (by omega) (by rw [he1, ite_eq_left hbt]) ?_
            · simp only [hi']; omega
            · simp only [ye]; norm_num; exact yK
          · refine low (t + 1) ht (by omega) 0 (by simp [hi']) (by norm_num) (by omega) (by rw [he0, ite_eq_right hbt]) ?_
            simp only [ye, ite_true]; exact ih (by omega)
    have yP : ψ (Pi.single .P 1) = 0 := by
      have hn1 := hn m
      have h1 := fC m (n m - 1) 2 (mem_cset.2 ⟨by omega, by omega, by norm_num, by omega⟩)
      have h2 := hθh m (n m - 1) 2 (Or.inl rfl) (by omega) (by rw [he2]; nlinarith)
      simp only [he2, ye, yall m hm] at h1 h2
      norm_num at h1 h2
      nlinarith
    have hall : ∀ s, ψ (Pi.single s 1) = 0 := by
      intro s
      cases s with
      | K => exact yK
      | P => exact yP
      | F q =>
        obtain ⟨⟨t, k⟩, hq⟩ := q
        obtain ⟨a, b'⟩ := mem_fset.1 hq
        rw [hy t a k b']; exact yall t (by omega)
      | C c =>
        obtain ⟨a, b', c', d⟩ := mem_cset.1 c.2
        rw [(ann ψ hR c).1, yenz]
        have h1 : ψ (Pi.single (lowF c) 1) = y c.1.1 := hy c.1.1 a c.1.2.1 b'.le
        rw [h1, yall _ (ct c)]
        simp only [ye, yK, yP, yall (c.1.1 - 1) ((Nat.sub_le _ _).trans (ct c))]; simp
    obtain ⟨x, hx⟩ := Om_nonempty (T := L + 1) (n := n) W hW
    have := hneg x hx
    rw [fun_eq] at this
    simp [hall] at this
  obtain ⟨x0, hx0, y0, hy0⟩ := hex
  -- a safe state with the same fluxes
  have hrate : ∀ x : Species (L + 1) n → ℝ, (∀ s, 0 < x s) → ∃ k : Reaction (L + 1) n → ℝ, (∀ r, 0 < k r) ∧ (net (L + 1) n).rate k x = w := by
    intro x hx
    have hprod : ∀ r, 0 < ∏ s, x s ^ (net (L + 1) n).reactant r s := fun r => Finset.prod_pos (fun s _ => pow_pos (hx s) _)
    exact ⟨fun r => w r / ∏ s, x s ^ (net (L + 1) n).reactant r s, fun r => div_pos (hw r) (hprod r), by
      ext r; unfold RNetwork.rate; exact div_mul_cancel₀ _ (hprod r).ne'⟩
  have hWst : 0 < max (Wst (L + 1) n) 1 := lt_max_of_lt_right one_pos
  obtain ⟨x1, hx1⟩ := Om_nonempty (T := L + 1) (n := n) (max (Wst (L + 1) n) 1) hWst
  obtain ⟨k1, hk1, hr1⟩ := hrate x1 hx1.1
  have hW0 : 0 < Wst (L + 1) n := by
    have h1 := Wst_ge (L + 1) n (by omega) hn 0 (by omega)
    have h2 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
    linarith
  have st1 := S151_net (L + 1) n (by omega) hn k1 x1 ⟨hk1, hx1.1, by rw [hr1]; exact hws⟩ (fun E hE => by
    have h1 := hx1.2 E hE
    have h2 : 0 ≤ ∑ s ∈ (univ.filter (fun c => enz c = E)).image .C, x1 s := Finset.sum_nonneg (fun s _ => (hx1.1 s).le)
    unfold loading
    rw [div_le_div_iff₀ (hx1.1 E) hW0]
    have := mul_le_mul_of_nonneg_right (le_max_left (Wst (L + 1) n) 1) h2
    linarith)
  rw [jac_eq, hr1] at st1
  obtain ⟨x, hxO, hxp, hxn⟩ := exists_negative (net (L + 1) n) w x1 st1 (Om (L + 1) n W) (Om_open W) x0 hx0 hx0.1 z y0 hz1
    (fun s => (congrFun hy0 s).symm) ⟨.K, by simp [z, mk]⟩
  obtain ⟨k, hk, hr⟩ := hrate x hxp
  exact ⟨k, x, ⟨hk, hxp, by rw [hr]; exact hws⟩, hxO, by rw [jac_eq, hr]; exact hxn⟩

end EL.Cascade
