/-
  **Corollary 6 of the paper**: the n-site cycle with the affinity η > 0 on every step.  With T = tanh (η/4) the safe loading is exactly
  1/(n T - 1) if n T > 1, and every loading is safe if n T ≤ 1.

  A step is c (z_K - z_F) with 0 ≤ c ≤ T (`Direction`).  Safe side: if z_K > z_F, the forms increase by at most n T (z_K - z_F) in all, and the
  substrate part of a complex lies inside its step, so it is less than n T (z_K - z_F) away from both ends.  To explain both enzymes the
  tier would have to reach (W + 1)(z_K - z_F).  Unsafe side: c = T on every step.
-/
import EnzymeLoadingLean.Direction

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

theorem tanh_exp (η : ℝ) : Real.tanh (η / 4) * (Real.exp (η / 2) + 1) = Real.exp (η / 2) - 1 := by
  have h : Real.exp (η / 2) = Real.exp (η / 4) * Real.exp (η / 4) := by rw [← Real.exp_add]; ring_nf
  have p := Real.exp_pos (η / 4)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h, Real.exp_neg]
  field_simp

/-- a net flux at the affinity η or less -/
theorem flux_le (η J a b : ℝ) (hη : 0 < η) (ha : 0 < a) (hb : 0 < b) (hJ : 0 ≤ J) (h : (a + J) * (b + J) ≤ Real.exp η * (a * b)) : J / (a + b + J) ≤ Real.tanh (η / 4) := by
  have hg : Real.exp η = Real.exp (η / 2) * Real.exp (η / 2) := by rw [← Real.exp_add]; ring_nf
  have g1 : 1 < Real.exp (η / 2) := Real.one_lt_exp_iff.2 (by linarith)
  have hT := tanh_exp η
  rw [hg] at h
  generalize Real.exp (η / 2) = g at *
  generalize Real.tanh (η / 4) = T at *
  have key : 2 * J ≤ (g - 1) * (a + b) := by
    by_contra hc; push Not at hc
    have s : 0 < a + b := by linarith
    have q1 : (g - 1) * (a + b) * ((g - 1) * (a + b)) < 2 * J * (2 * J) := mul_self_lt_mul_self (mul_nonneg (by linarith) s.le) hc
    have q2 : (g - 1) * (a + b) * (a + b) < 2 * J * (a + b) := mul_lt_mul_of_pos_right hc s
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ g * g - 1) (mul_self_nonneg (a - b))]
  rw [div_le_iff₀ (by linarith)]
  have : (g + 1) * J ≤ (g + 1) * (T * (a + b + J)) := by
    rw [show (g + 1) * (T * (a + b + J)) = T * (g + 1) * (a + b + J) by ring, hT]; nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- smaller net fluxes have a smaller affinity: pairs u_j, u_j + J -/
theorem shrink_le (G J t : ℝ) (hJ : 0 ≤ J) (t1 : t ≤ 1) (t0 : 0 ≤ t) (v1 v2 v3 v4 : ℝ) (p1 : 0 < v1) (p2 : 0 < v2) (p3 : 0 < v3) (p4 : 0 < v4) (hG : 0 < G)
    (h : (v1 + J) * (v2 + J) * ((v3 + J) * (v4 + J)) ≤ G * (v1 * v2 * (v3 * v4))) :
    (v1 + J / 2 + t * (J / 2)) * (v2 + J / 2 + t * (J / 2)) * ((v3 + J / 2 + t * (J / 2)) * (v4 + J / 2 + t * (J / 2))) ≤
      G * ((v1 + J / 2 - t * (J / 2)) * (v2 + J / 2 - t * (J / 2)) * ((v3 + J / 2 - t * (J / 2)) * (v4 + J / 2 - t * (J / 2)))) := by
  have one : ∀ v, 0 < v → 0 < v + J / 2 - t * (J / 2) ∧ 0 ≤ (v + J / 2 + t * (J / 2)) * v ∧ (v + J / 2 + t * (J / 2)) * v ≤ (v + J) * (v + J / 2 - t * (J / 2)) := fun v hv => by
    have := mul_nonneg t0 hJ; have := mul_nonneg (sub_nonneg.2 t1) hJ
    refine ⟨by linarith, mul_nonneg (by linarith) hv.le, ?_⟩
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 t1) hJ) (by linarith : 0 ≤ 2 * v + J)]
  obtain ⟨a1, b1, c1⟩ := one v1 p1; obtain ⟨a2, b2, c2⟩ := one v2 p2; obtain ⟨a3, b3, c3⟩ := one v3 p3; obtain ⟨a4, b4, c4⟩ := one v4 p4
  have m1 := mul_le_mul (mul_le_mul c1 c2 b2 (b1.trans c1)) (mul_le_mul c3 c4 b4 (b3.trans c3)) (mul_nonneg b3 b4) ((mul_nonneg b1 b2).trans (mul_le_mul c1 c2 b2 (b1.trans c1)))
  have m2 := mul_le_mul_of_nonneg_right h (mul_pos (mul_pos a1 a2) (mul_pos a3 a4)).le
  refine le_of_mul_le_mul_right ?_ (mul_pos (mul_pos p1 p2) (mul_pos p3 p4))
  calc _ = _ := by ring
    _ ≤ _ := m1
    _ = _ := by ring
    _ ≤ _ := m2
    _ = _ := by ring

/-- a sequence with steps at most S -/
theorem chain_le (Z : ℕ → ℝ) (n : ℕ) (S : ℝ) (h : ∀ i < n, Z (i + 1) - Z i ≤ S) (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ n) : Z k - Z j ≤ ((k : ℝ) - j) * S := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih => have := ih (by omega); have := h k (by omega); push_cast; linarith

/-- both enzymes cannot be explained if z_K > z_F -/
theorem aff_core (n : ℕ) (Z : ℕ → ℝ) (T ω K F : ℝ) (hT : 0 < T) (hω : n * T ≤ ω) (ω0 : 0 < ω) (hD : F < K) (hs : ∀ i < n, 0 ≤ Z (i + 1) - Z i ∧ Z (i + 1) - Z i ≤ T * (K - F)) (h0 : Z 0 ≤ 0) (hn : 0 ≤ Z n)
    (i j : ℕ) (hi : i < n) (hj : j < n) (θ θ' : ℝ) (t0 : 0 < θ) (t1 : θ < 1) (t0' : 0 < θ') (t1' : θ' < 1)
    (hK : (0 ≤ K ∧ (1 - θ) * Z i + θ * Z (i + 1) ≤ -(ω * K)) ∨ (K ≤ 0 ∧ -(ω * K) ≤ (1 - θ) * Z i + θ * Z (i + 1)))
    (hF : (0 ≤ F ∧ (1 - θ') * Z j + θ' * Z (j + 1) ≤ -(ω * F)) ∨ (F ≤ 0 ∧ -(ω * F) ≤ (1 - θ') * Z j + θ' * Z (j + 1))) : False := by
  have S0 : 0 < T * (K - F) := mul_pos hT (by linarith)
  have ch := chain_le Z n _ (fun i h => (hs i h).2)
  have bd : (n : ℝ) * (T * (K - F)) ≤ ω * (K - F) := by nlinarith
  -- the substrate part of a complex is less than n T (K - F) away from the ends
  have near : ∀ i < n, ∀ θ : ℝ, 0 < θ → θ < 1 → Z n - ((1 - θ) * Z i + θ * Z (i + 1)) < ω * (K - F) ∧ ((1 - θ) * Z i + θ * Z (i + 1)) - Z 0 < ω * (K - F) := fun i hi θ t0 t1 => by
    have a := ch (i + 1) n hi le_rfl; have b := ch 0 i (Nat.zero_le _) hi.le; have c := hs i hi
    have i1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    push_cast at a b
    have d1 : (1 - θ) * (Z (i + 1) - Z i) < T * (K - F) := by nlinarith
    have d2 : θ * (Z (i + 1) - Z i) < T * (K - F) := by nlinarith
    constructor <;> nlinarith
  have aK := near i hi θ t0 t1; have aF := near j hj θ' t0' t1'
  rcases hK with ⟨k0, k1⟩ | ⟨k0, k1⟩ <;> rcases hF with ⟨f0, f1⟩ | ⟨f0, f1⟩
  · nlinarith [mul_nonneg ω0.le f0]
  · have : -(ω * F) ≤ Z n := by
      have a := hs j hj; have b := ch 0 j (Nat.zero_le _) hj.le
      have mono : ∀ k, j + 1 ≤ k → k ≤ n → Z (j + 1) ≤ Z k := fun k hk => by
        induction k, hk using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ k hk ih => intro h; have := ih (by omega); have := (hs k (by omega)).1; linarith
      have := mono n hj le_rfl; nlinarith
    linarith [aK.1]
  · linarith
  · nlinarith [mul_nonneg ω0.le (neg_nonneg.2 k0)]

section
variable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] {A : Arch τ ε}

theorem rate_eq (k : A.Re → ℝ) (x : A.Sp → ℝ) (r : A.Re) : A.net.rate k x r = k r * ((A.lhs r).map x).prod := by
  have : ∀ l : List A.Sp, ∏ s, x s ^ l.count s = (l.map x).prod := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.count_cons, pow_add, Finset.prod_mul_distrib, ih, List.map_cons, List.prod_cons]
      rw [mul_comm]; congr 1
      rw [Finset.prod_congr rfl (g := fun s => if a = s then x s else 1) (fun s _ => by by_cases h : a = s <;> simp [h])]
      simp
  unfold RNetwork.rate; congr 1; exact this _

/-- the substrates and enzymes cancel in the affinity of a step -/
theorem affinity_rate (k : A.Re → ℝ) (x : A.Sp → ℝ) (hx : ∀ s, 0 < x s) (G : ℝ) (c c' : A.Cpx) (h1 : A.low c = A.low c') (h2 : A.high c = A.high c') :
    k (c, 0) * k (c, 2) * (k (c', 1) * k (c', 3)) = G * (k (c, 1) * k (c, 3) * (k (c', 0) * k (c', 2))) ↔
      A.net.rate k x (c, 0) * A.net.rate k x (c, 2) * (A.net.rate k x (c', 1) * A.net.rate k x (c', 3)) = G * (A.net.rate k x (c, 1) * A.net.rate k x (c, 3) * (A.net.rate k x (c', 0) * A.net.rate k x (c', 2))) := by
  simp only [rate_eq, Arch.lhs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h1, h2]
  have p : 0 < x (.inl (A.enz c)) * x (.inl (A.low c')) * x (.inr c) * x (.inr c') * x (.inl (A.enz c')) * x (.inl (A.high c')) := by
    have := hx (.inl (A.enz c)); have := hx (.inl (A.low c')); have := hx (.inr c); have := hx (.inr c'); have := hx (.inl (A.enz c')); have := hx (.inl (A.high c')); positivity
  constructor
  · intro h; linear_combination (x (.inl (A.enz c)) * x (.inl (A.low c')) * x (.inr c) * x (.inr c') * x (.inl (A.enz c')) * x (.inl (A.high c'))) * h
  · intro h; refine mul_left_cancel₀ p.ne' ?_; linear_combination h

theorem same_step {c c' : A.Cpx} (h : A.low c = A.low c') : A.high c = A.high c' ∧ ∃ t i, ∃ e e' : A.act t i, c = ⟨t, i, e⟩ ∧ c' = ⟨t, i, e'⟩ := by
  obtain ⟨t, i, e⟩ := c; obtain ⟨t', i', e'⟩ := c'
  unfold Arch.low at h
  have h := Sum.inr.inj h
  obtain rfl : t = t' := congrArg Sigma.fst h
  have h := eq_of_heq (Sigma.mk.inj h).2
  obtain rfl : i = i' := Fin.castSucc_injective _ h
  exact ⟨rfl, t, i, e, e', rfl, rfl⟩
end

section
variable (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t)

theorem act1 (t : Fin 1) (i) : (netKP 1 one_pos n hn).act t i = {.inl 0, .inl 1} := by
  ext f
  refine (mem_act t i f).trans ?_
  rw [mem_insert, mem_singleton]
  constructor
  · rintro (⟨e, _, rfl⟩ | ⟨h, _⟩)
    · fin_cases e; exacts [Or.inl rfl, Or.inr rfl]
    · omega
  · rintro (rfl | rfl); exacts [Or.inl ⟨0, by simp [extKP], rfl⟩, Or.inl ⟨1, by simp [extKP], rfl⟩]

/-- the class of the safe side: the kinase and the phosphatase complex of a step carry a flux J ≥ 0 of affinity at most η -/
def Aff (η : ℝ) (w : (netKP 1 one_pos n hn).Re → ℝ) : Prop := ∀ c c' : (netKP 1 one_pos n hn).Cpx, (netKP 1 one_pos n hn).enz c = .inl 0 → (netKP 1 one_pos n hn).enz c' = .inl 1 →
  (netKP 1 one_pos n hn).low c = (netKP 1 one_pos n hn).low c' → w (c, 1) ≤ w (c, 0) ∧ w (c, 0) * w (c, 2) * (w (c', 1) * w (c', 3)) ≤ Real.exp η * (w (c, 1) * w (c, 3) * (w (c', 0) * w (c', 2)))

/-- the four reactions of a step at a steady state have the same net flux -/
theorem flux4 (w : (netKP 1 one_pos n hn).Re → ℝ) (hs : ∀ s, ∑ r, (netKP 1 one_pos n hn).net.stoich s r * w r = 0) (c c' : (netKP 1 one_pos n hn).Cpx) (h1 : (netKP 1 one_pos n hn).enz c = .inl 0)
    (h2 : (netKP 1 one_pos n hn).enz c' = .inl 1) (h : (netKP 1 one_pos n hn).low c = (netKP 1 one_pos n hn).low c') :
    w (c, 2) = w (c, 3) + (w (c, 0) - w (c, 1)) ∧ w (c', 1) = w (c', 0) + (w (c, 0) - w (c, 1)) ∧ w (c', 3) = w (c', 2) + (w (c, 0) - w (c, 1)) := by
  obtain ⟨_, t, i, ⟨e, he⟩, ⟨e', he'⟩, rfl, rfl⟩ := same_step h
  obtain rfl : e = .inl 0 := h1
  obtain rfl : e' = .inl 1 := h2
  have b := bal_rung _ w hs t i
  rw [sum_two (act1 n hn t i) he he' (by simp)] at b
  have b1 := bal_cpx _ w hs ⟨t, i, _, he⟩; have b2 := bal_cpx _ w hs ⟨t, i, _, he'⟩
  refine ⟨by linarith, by linarith, by linarith⟩

theorem aff_of (η : ℝ) (hη : 0 < η) (k) (x) (hst : (netKP 1 one_pos n hn).net.PosSteadyState k x) (ha : (netKP 1 one_pos n hn).Affinity (fun _ => .inl 0) (fun _ => .inl 1) η k) :
    Aff n hn η ((netKP 1 one_pos n hn).net.rate k x) := fun c c' h1 h2 h => by
  have pos : ∀ r, 0 < (netKP 1 one_pos n hn).net.rate k x r := fun r => mul_pos (hst.1 r) (Finset.prod_pos (fun s _ => pow_pos (hst.2.1 s) _))
  have e := (affinity_rate k x hst.2.1 (Real.exp η) c c' h (same_step h).1).1 (ha c c' h1 h2 h)
  obtain ⟨f1, f2, f3⟩ := flux4 n hn _ hst.2.2 c c' h1 h2 h
  refine ⟨?_, e.le⟩
  by_contra hc; push Not at hc
  have a := mul_lt_mul'' (mul_lt_mul'' hc (show (netKP 1 one_pos n hn).net.rate k x (c, 2) < (netKP 1 one_pos n hn).net.rate k x (c, 3) by linarith) (pos _).le (pos _).le)
    (mul_lt_mul'' (show (netKP 1 one_pos n hn).net.rate k x (c', 1) < (netKP 1 one_pos n hn).net.rate k x (c', 0) by linarith) (show (netKP 1 one_pos n hn).net.rate k x (c', 3) < (netKP 1 one_pos n hn).net.rate k x (c', 2) by linarith) (pos _).le (pos _).le)
    (mul_pos (pos _) (pos _)).le (mul_pos (pos _) (pos _)).le
  rw [e] at a
  have g : 1 ≤ Real.exp η := (Real.one_lt_exp_iff.2 hη).le
  have p := mul_pos (mul_pos (pos (c, 1)) (pos (c, 3))) (mul_pos (pos (c', 0)) (pos (c', 2)))
  nlinarith

theorem aff_shrink (η : ℝ) (w) (hw : ∀ r, 0 < w r) (hs : ∀ s, ∑ r, (netKP 1 one_pos n hn).net.stoich s r * w r = 0) (H : Aff n hn η w) (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    Aff n hn η (shrink (netKP 1 one_pos n hn).rev w t) := fun c c' h1 h2 h => by
  obtain ⟨a, b⟩ := H c c' h1 h2 h
  obtain ⟨f1, f2, f3⟩ := flux4 n hn w hs c c' h1 h2 h
  obtain ⟨J, eJ⟩ : ∃ J, J = w (c, 0) - w (c, 1) := ⟨_, rfl⟩
  have f0 : w (c, 0) = w (c, 1) + J := by linarith
  rw [← eJ] at f1 f2 f3
  have J0 : 0 ≤ J := by linarith
  rw [f0, f1, f2, f3] at b
  have key := shrink_le (Real.exp η) J t J0 t1 t0 _ _ _ _ (hw (c, 1)) (hw (c, 3)) (hw (c', 0)) (hw (c', 2)) (Real.exp_pos η) (by linarith)
  have s0 : ∀ C, shrink (netKP 1 one_pos n hn).rev w t (C, 0) = (w (C, 0) + w (C, 1)) / 2 + t * ((w (C, 0) - w (C, 1)) / 2) := fun _ => rfl
  have s1 : ∀ C, shrink (netKP 1 one_pos n hn).rev w t (C, 1) = (w (C, 1) + w (C, 0)) / 2 + t * ((w (C, 1) - w (C, 0)) / 2) := fun _ => rfl
  have s2 : ∀ C, shrink (netKP 1 one_pos n hn).rev w t (C, 2) = (w (C, 2) + w (C, 3)) / 2 + t * ((w (C, 2) - w (C, 3)) / 2) := fun _ => rfl
  have s3 : ∀ C, shrink (netKP 1 one_pos n hn).rev w t (C, 3) = (w (C, 3) + w (C, 2)) / 2 + t * ((w (C, 3) - w (C, 2)) / 2) := fun _ => rfl
  rw [s0, s1, s2, s3, s0, s1, s2, s3, f0, f1, f2, f3]
  refine ⟨by nlinarith [mul_nonneg t0 J0], ?_⟩
  convert key using 1 <;> ring

/-- the enzyme of the complex c is explained by its substrate part -/
def Ex (W : ℝ) (z : (netKP 1 one_pos n hn).Free → ℝ) (q : (netKP 1 one_pos n hn).Cpx → ℝ) (e : Fin 2) : Prop := ∃ c, (netKP 1 one_pos n hn).enz c = .inl e ∧
  ((0 ≤ z (.inl e) ∧ q c ≤ -((W + 1) * z (.inl e))) ∨ (z (.inl e) ≤ 0 ∧ -((W + 1) * z (.inl e)) ≤ q c))

theorem aff_pos (T W : ℝ) (hT : 0 < T) (hW : 0 < W) (hω : (n 0 : ℝ) * T ≤ W + 1) (z : (netKP 1 one_pos n hn).Free → ℝ) (q : (netKP 1 one_pos n hn).Cpx → ℝ)
    (st : ∀ i, ∃ c : ℝ, 0 ≤ c ∧ c ≤ T ∧ z (.inr ⟨0, Fin.succ i⟩) - z (.inr ⟨0, Fin.castSucc i⟩) = c * (z (.inl 0) - z (.inl 1))) (m1 : ∃ k, z (.inr ⟨0, k⟩) ≤ 0) (m2 : ∃ k, 0 ≤ z (.inr ⟨0, k⟩))
    (mid : ∀ c, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ q c = (1 - θ) * z ((netKP 1 one_pos n hn).low c) + θ * z ((netKP 1 one_pos n hn).high c)) (eK : Ex n hn W z q 0) (eF : Ex n hn W z q 1) (hD : z (.inl 1) < z (.inl 0)) : False := by
  let Z : ℕ → ℝ := fun j => if h : j < n 0 + 1 then z (.inr ⟨0, ⟨j, h⟩⟩) else 0
  have eZ : ∀ j : Fin (n 0 + 1), Z j = z (.inr ⟨0, j⟩) := fun j => dite_eq_left j.2
  have hs : ∀ i < n 0, 0 ≤ Z (i + 1) - Z i ∧ Z (i + 1) - Z i ≤ T * (z (.inl 0) - z (.inl 1)) := fun i hi => by
    obtain ⟨c, c0, c1, e⟩ := st ⟨i, hi⟩
    have e3 := eZ (Fin.succ ⟨i, hi⟩); have e4 := eZ (Fin.castSucc ⟨i, hi⟩)
    simp only [Fin.val_succ, Fin.val_castSucc] at e3 e4
    have e' : Z (i + 1) - Z i = c * (z (.inl 0) - z (.inl 1)) := by rw [e3, e4]; exact e
    rw [e']
    exact ⟨mul_nonneg c0 (by linarith), mul_le_mul_of_nonneg_right c1 (by linarith)⟩
  have mono := chain_le (fun i => -Z i) (n 0) 0 (fun i hi => by have := (hs i hi).1; linarith)
  obtain ⟨k, hk⟩ := m1; obtain ⟨k', hk'⟩ := m2
  have hk := (eZ k).trans_le hk; have hk' := hk'.trans_eq (eZ k').symm
  have a := mono 0 k (Nat.zero_le _) (by have := k.2; exact Nat.lt_succ_iff.1 this); have b := mono k' (n 0) (by have := k'.2; exact Nat.lt_succ_iff.1 this) le_rfl
  rw [mul_zero] at a b
  -- the complexes
  have sub : ∀ e, Ex n hn W z q e → ∃ i < n 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ((0 ≤ z (.inl e) ∧ (1 - θ) * Z i + θ * Z (i + 1) ≤ -((W + 1) * z (.inl e))) ∨ (z (.inl e) ≤ 0 ∧ -((W + 1) * z (.inl e)) ≤ (1 - θ) * Z i + θ * Z (i + 1))) := by
    rintro e ⟨⟨t, i, f⟩, _, h⟩
    obtain rfl : t = 0 := Subsingleton.elim _ _
    obtain ⟨θ, t0, t1, e'⟩ := mid ⟨0, i, f⟩
    have e3 : Z (i.1 + 1) = z ((netKP 1 one_pos n hn).high ⟨0, i, f⟩) := eZ (Fin.succ i)
    have e4 : Z i.1 = z ((netKP 1 one_pos n hn).low ⟨0, i, f⟩) := eZ (Fin.castSucc i)
    refine ⟨i.1, i.2, θ, t0, t1, ?_⟩
    rw [e3, e4, ← e']; exact h
  obtain ⟨i, hi, θ, t0, t1, u⟩ := sub 0 eK; obtain ⟨j, hj, θ', t0', t1', u'⟩ := sub 1 eF
  exact aff_core (n 0) Z T (W + 1) _ _ hT hω (by linarith) hD hs (by linarith) (by linarith) i j hi hj θ θ' t0 t1 t0' t1' u u'

/-- **the safe side** -/
theorem aff_safe (η : ℝ) (hη : 0 < η) (W : ℝ) (hW : 0 < W) (hT : (n 0 : ℝ) * Real.tanh (η / 4) ≤ W + 1) (k) (x) (hst : (netKP 1 one_pos n hn).net.PosSteadyState k x)
    (ha : (netKP 1 one_pos n hn).Affinity (fun _ => .inl 0) (fun _ => .inl 1) η k) (hl : (netKP 1 one_pos n hn).LoadLE x (1 / W)) : StableSign ((netKP 1 one_pos n hn).net.jac k x) (netKP 1 one_pos n hn).net.rank := by
  have Tpos : 0 < Real.tanh (η / 4) := by
    have h := tanh_exp η
    have g1 : 1 < Real.exp (η / 2) := Real.one_lt_exp_iff.2 (by linarith)
    by_contra hc; push Not at hc; nlinarith
  refine safe_class (Aff n hn η) (fun w h1 h2 h3 t t0 t1 => aff_shrink n hn η w h1 h2 h3 t t0 t1) W hW (fun w z q lo hi hw Tn h1 h2 h3 => ?_) k x hst hl (aff_of n hn η hη k x hst ha)
  have mK : ∀ i, (.inl 0 : (netKP 1 one_pos n hn).Free) ∈ (netKP 1 one_pos n hn).act 0 i := fun i => by rw [act1]; simp
  have mF : ∀ i, (.inl 1 : (netKP 1 one_pos n hn).Free) ∈ (netKP 1 one_pos n hn).act 0 i := fun i => by rw [act1]; simp
  -- the steps
  have st : ∀ i, ∃ c : ℝ, 0 ≤ c ∧ c ≤ Real.tanh (η / 4) ∧ z (.inr ⟨0, Fin.succ i⟩) - z (.inr ⟨0, Fin.castSucc i⟩) = c * (z (.inl 0) - z (.inl 1)) := fun i => by
    obtain ⟨J, a, b, p1, p2, p3, p4, e1, e2, e3, e4, e5, e6⟩ := step_two Tn (act1 n hn 0 i) (mK i) (mF i) (by simp)
    obtain ⟨u1, u2⟩ := hw ⟨0, i, _, mK i⟩ ⟨0, i, _, mF i⟩ rfl rfl rfl
    have J0 : 0 ≤ J := by rw [e1]; exact sub_nonneg.2 u1
    refine ⟨_, by positivity, flux_le η J a b hη p1 p2 J0 ?_, e6⟩
    rw [e2, e5]; nth_rw 1 [e3]; rw [e4]
    unfold Arch.up Arch.down
    have s1 := add_pos (Tn.pos (⟨0, i, _, mK i⟩, 1)) (Tn.pos (⟨0, i, _, mK i⟩, 2)); have s2 := add_pos (Tn.pos (⟨0, i, _, mF i⟩, 1)) (Tn.pos (⟨0, i, _, mF i⟩, 2))
    rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right u2 (mul_pos s1 s2).le
  have mix : lo 0 ≤ 0 ∧ 0 ≤ hi 0 := by
    by_contra hc
    exact h3 (fun _ => False) ⟨fun t a b => hc (by obtain rfl : t = 0 := Subsingleton.elim _ _
                                                   exact ⟨a, b⟩), fun _ _ _ _ h _ => h, fun _ h _ => h⟩ (.inr 0)
  obtain ⟨k1, k2, e1, e2⟩ := h2 0
  have ex : ∀ e : Fin 2, Ex n hn W z q e := fun e => by
    refine h3 (fun l => match l with
      | .inl e => Ex n hn W z q e
      | .inr _ => True) ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun c _ h => ?_⟩ (.inl e)
    rcases hc : (netKP 1 one_pos n hn).enz c with e | f
    · rw [hc] at h; exact ⟨c, hc, h⟩
    · trivial
  rcases lt_trichotomy (z (.inl 1)) (z (.inl 0)) with hD | hD | hD
  · exact (aff_pos n hn _ W Tpos hW hT z q st ⟨k1, by rw [← e1]; exact mix.1⟩ ⟨k2, by rw [← e2]; exact mix.2⟩ Tn.mid (ex 0) (ex 1) hD).elim
  · -- equal enzymes: the tier is constant
    have cst : ∀ k k', z (.inr ⟨0, k⟩) = z (.inr ⟨0, k'⟩) := by
      have e : ∀ i, z (.inr ⟨0, Fin.succ i⟩) = z (.inr ⟨0, Fin.castSucc i⟩) := fun i => by obtain ⟨c, _, _, e⟩ := st i; rw [hD, sub_self, mul_zero] at e; linarith
      have m : Monotone (fun k => z (.inr ⟨0, k⟩)) := Fin.monotone_iff_le_succ.2 (fun i => (e i).ge)
      have m' : Antitone (fun k => z (.inr ⟨0, k⟩)) := Fin.antitone_iff_succ_le.2 (fun i => (e i).le)
      intro k k'
      rcases le_total k k' with h | h; exacts [le_antisymm (m h) (m' h), le_antisymm (m' h) (m h)]
    have z0 : ∀ k, z (.inr ⟨0, k⟩) = 0 := fun k => le_antisymm (by rw [cst k k1, ← e1]; exact mix.1) (by rw [cst k k2, ← e2]; exact mix.2)
    rintro (e | ⟨t, k⟩)
    · obtain ⟨⟨t, i, f⟩, _, h⟩ := ex e
      obtain rfl : t = 0 := Subsingleton.elim _ _
      obtain ⟨θ, _, _, e'⟩ := Tn.mid ⟨0, i, f⟩
      have q0 : q ⟨0, i, f⟩ = 0 := by rw [e', show z ((netKP 1 one_pos n hn).low ⟨0, i, f⟩) = 0 from z0 _, show z ((netKP 1 one_pos n hn).high ⟨0, i, f⟩) = 0 from z0 _]; ring
      rw [q0] at h
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith
    · obtain rfl : t = 0 := Subsingleton.elim _ _
      exact z0 k
  · refine (aff_pos n hn _ W Tpos hW hT (fun f => -z f) (fun c => -q c) (fun i => ?_) ⟨k2, by rw [← e2]; linarith [mix.2]⟩ ⟨k1, by rw [← e1]; linarith [mix.1]⟩ (fun c => ?_) ?_ ?_ (by linarith)).elim
    · obtain ⟨c, c0, c1, e⟩ := st i; exact ⟨c, c0, c1, by linear_combination -e⟩
    · obtain ⟨θ, t0, t1, e⟩ := Tn.mid c; exact ⟨θ, t0, t1, by rw [e]; ring⟩
    all_goals
      first | obtain ⟨c, hc, h⟩ := ex 0; refine ⟨c, hc, ?_⟩; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> [right; left] <;> constructor <;> linarith
            | obtain ⟨c, hc, h⟩ := ex 1; refine ⟨c, hc, ?_⟩; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> [right; left] <;> constructor <;> linarith

/-- **the unsafe side** -/
theorem aff_unsafe (η : ℝ) (hη : 0 < η) (hT : 1 < (n 0 : ℝ) * Real.tanh (η / 4)) (lam : ℝ) (hlam : 1 / ((n 0 : ℝ) * Real.tanh (η / 4) - 1) < lam) : ∃ k x, (netKP 1 one_pos n hn).net.PosSteadyState k x ∧
    (netKP 1 one_pos n hn).Affinity (fun _ => .inl 0) (fun _ => .inl 1) η k ∧ (netKP 1 one_pos n hn).LoadLE x lam ∧
    ∃ μ : ℝ, 0 < μ ∧ ∃ v : (netKP 1 one_pos n hn).Sp → ℝ, v ≠ 0 ∧ ((netKP 1 one_pos n hn).net.jac k x).mulVec v = μ • v := by
  have h0 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
  have hTe := tanh_exp η
  have g1 : 1 < Real.exp (η / 2) := Real.one_lt_exp_iff.2 (by linarith)
  have hg : Real.exp η = Real.exp (η / 2) * Real.exp (η / 2) := by rw [← Real.exp_add]; ring_nf
  obtain ⟨T, eT⟩ : ∃ T, T = Real.tanh (η / 4) := ⟨_, rfl⟩
  rw [← eT] at hT hlam hTe
  have T0 : 0 < T := by by_contra hc; push Not at hc; nlinarith
  have T1 : T < 1 := by by_contra hc; push Not at hc; nlinarith
  have ha : 0 < (n 0 : ℝ) * T - 1 := by linarith
  have hl : 0 < lam := (one_div_pos.2 ha).trans hlam
  obtain ⟨W, w1, w2⟩ := exists_between ((one_div_lt ha hl).1 hlam)
  have hW : 0 < W := (one_div_pos.2 hl).trans w1
  have P : PathIn (netKP 1 one_pos n hn) 1 n extKP id Sum.inl := path_in
  refine Exists.elim (path_wit_full P one_pos W (fun e => if e = 0 then 1 else -1) (fun _ => -(n 0 * T)) (fun _ => n 0 * T) (fun _ _ => False) (fun _ => False) (fun t ht u w huw hE _ => ?_) (fun cE cT H => ?_)) (fun z h => ?_)
  · obtain rfl : t = 0 := by omega
    have a := hE 0 (by simp [extKP]); have b := hE 1 (by simp [extKP])
    simp only [ite_true, one_ne_zero, ite_false] at a b
    exact width_of _ 1 (-1) u w _ (by linarith) a b (by nlinarith) (by nlinarith)
  · have T0 : cT 0 := H.m 0 one_pos (by nlinarith)
    refine ⟨fun e => ?_, fun t ht => by obtain rfl : t = 0 := by omega
                                        exact T0⟩
    fin_cases e
    · exact H.s 0 one_pos 0 (by simp [extKP]) (by simp) T0 (Or.inl (by simp; linarith))
    · exact H.s 0 one_pos 1 (by simp [extKP]) (by simp) T0 (Or.inr (by simp; linarith))
  · obtain ⟨d, H, zl, zv⟩ := h
    obtain ⟨_, hf, h0'⟩ := H.whole (fun t => mem_image.2 ⟨t, mem_univ _, rfl⟩)
    have zK : z (.inl 0) = 1 := zv 0
    have zF : z (.inl 1) = -1 := (zv 1).trans (by simp)
    -- some safe loading
    have hsafe : (netKP 1 one_pos n hn).Safe (1 / (n 0 : ℝ)) := safe_of_cert _ (by linarith) (by
      have := tier_cert (A := netKP 1 one_pos n hn) (n 0 : ℝ) (by linarith) 0 (fun i k h => by rw [act1] at h; simp at h) (by show ((n 0 : ℕ) : ℝ) - 1 ≤ n 0; linarith)
      rwa [show ({0} : Finset (Fin 1)) = univ from rfl] at this)
    refine Exists.elim (unsafe_dir (A := netKP 1 one_pos n hn) (fun _ => .inl 0) (fun _ => .inl 1) (act1 n hn) (fun _ => by simp) W hW z (fun _ _ => T) (fun _ _ => ⟨T0, T1⟩) (fun t i => ?_) d hf h0' _ (by linarith) hsafe) (fun k h => ?_)
    · have e1 := zl t i.succ; have e2 := zl t i.castSucc
      obtain rfl : t = 0 := Subsingleton.elim _ _
      have hN : ((n 0 : ℕ) : ℝ) ≠ 0 := by linarith
      refine (congrArg₂ (· - ·) e1 e2).trans ?_
      rw [zK, zF]
      simp only [Fin.val_succ, Fin.val_castSucc]; push_cast
      show _ + _ * (_ / ((n 0 : ℕ) : ℝ)) - (_ + _ * (_ / ((n 0 : ℕ) : ℝ))) = _
      field_simp; ring
    · obtain ⟨x, a1, a2, a3, _, a5⟩ := h
      obtain ⟨b1, b2⟩ := unstable_state (by rwa [div_lt_iff₀ hl] at w1) hl a2 a3
      refine ⟨k, x, a1, fun c c' h1 h2 h => ?_, b1, b2⟩
      rw [affinity_rate k x a1.2.1 (Real.exp η) c c' h (same_step h).1]
      have p := (a5 c).1 h1; have r := (a5 c').2 h2
      have g : (1 + T) = Real.exp (η / 2) * (1 - T) := by linarith
      rw [g] at p r; rw [hg]
      have q : (1 - T) ≠ 0 := by linarith
      have p' : (netKP 1 one_pos n hn).net.rate k x (c, 0) * (netKP 1 one_pos n hn).net.rate k x (c, 2) = (netKP 1 one_pos n hn).net.rate k x (c, 1) * (netKP 1 one_pos n hn).net.rate k x (c, 3) * Real.exp (η / 2) := mul_right_cancel₀ q (by linear_combination p)
      have r' : (netKP 1 one_pos n hn).net.rate k x (c', 1) * (netKP 1 one_pos n hn).net.rate k x (c', 3) = (netKP 1 one_pos n hn).net.rate k x (c', 0) * (netKP 1 one_pos n hn).net.rate k x (c', 2) * Real.exp (η / 2) := mul_right_cancel₀ q (by linear_combination -r)
      rw [p', r']; ring
end
end EL.Gen
