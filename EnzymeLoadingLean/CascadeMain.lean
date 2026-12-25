/-
  Phase 44: **Theorem S151 for the cascade network** (`S151`): for every T ≥ 3, all sizes n ≥ 1, all positive rates and every
  positive steady state in which each enzyme (K, P, the top form of every tier but the last) has loading ≤ 1/W*, the Jacobian
  has the stable sign.
-/
import EnzymeLoadingLean.CascadeNet
import EnzymeLoadingLean.CascadeKernel
import EnzymeLoadingLean.SafeTransfer
import EnzymeLoadingLean.S58Inst
import EnzymeLoadingLean.ShortBase

set_option Elab.async false

namespace EL.Cascade
open Finset EL.Network EL.Mn EL.S58 EL.Path

section
variable {T : ℕ} {n : ℕ → ℕ}

/-- a function on species as functions on ℕ (value d outside the network) -/
def atF (d : ℝ) (x : Species T n → ℝ) (t k : ℕ) : ℝ := if h : (⟨t, k⟩ : Σ _ : ℕ, ℕ) ∈ fset T n then x (.F ⟨_, h⟩) else d
def atC (d : ℝ) (x : Species T n → ℝ) (t i r : ℕ) : ℝ := if h : (⟨t, i, r⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ cset T n then x (.C ⟨_, h⟩) else d
theorem atF_eq (d : ℝ) (x : Species T n → ℝ) (p : fset T n) : atF d x p.1.1 p.1.2 = x (.F p) := by
  unfold atF; rw [dite_eq_left (show (⟨p.1.1, p.1.2⟩ : Σ _ : ℕ, ℕ) ∈ fset T n from p.2)]
theorem atC_eq (d : ℝ) (x : Species T n → ℝ) (c : cset T n) : atC d x c.1.1 c.1.2.1 c.1.2.2 = x (.C c) := by
  unfold atC; rw [dite_eq_left (show (⟨c.1.1, c.1.2.1, c.1.2.2⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ cset T n from c.2)]
theorem low_eq (d : ℝ) (x : Species T n → ℝ) (c : cset T n) : x (lowF c) = atF d x c.1.1 c.1.2.1 := (atF_eq d x ⟨⟨c.1.1, c.1.2.1⟩, _⟩).symm
theorem high_eq (d : ℝ) (x : Species T n → ℝ) (c : cset T n) : x (highF c) = atF d x c.1.1 (c.1.2.1 + 1) := (atF_eq d x ⟨⟨c.1.1, c.1.2.1 + 1⟩, _⟩).symm
theorem enz_eq (d : ℝ) (x : Species T n → ℝ) (c : cset T n) : x (enz c) = zE n (atF d x) (x .K) (x .P) c.1.1 c.1.2.2 := by
  unfold enz zE; split_ifs
  · exact (atF_eq d x ⟨⟨c.1.1 - 1, n (c.1.1 - 1)⟩, _⟩).symm
  · rfl
  · rfl

/-- a test function given on ℕ -/
def mk (a b : ℝ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℝ) : Species T n → ℝ
  | .K => a | .P => b | .F p => f p.1.1 p.1.2 | .C c => g c.1.1 c.1.2.1 c.1.2.2
theorem mk_enz (a b : ℝ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℝ) (c : cset T n) : (mk a b f g : Species T n → ℝ) (enz c) = zE n f a b c.1.1 c.1.2.2 := by
  unfold enz zE; split_ifs <;> rfl

/-- one-way flux data of the reactions on ℕ -/
def atR (g : Reaction T n → ℝ) (j : Fin 4) (t i r : ℕ) : ℝ := if h : (⟨t, i, r⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ cset T n then g (⟨_, h⟩, j) else 0
theorem atR_eq (g : Reaction T n → ℝ) (j : Fin 4) (c : cset T n) : atR g j c.1.1 c.1.2.1 c.1.2.2 = g (c, j) := by
  unfold atR; rw [dite_eq_left (show (⟨c.1.1, c.1.2.1, c.1.2.2⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ cset T n from c.2)]

/-- **the balance of a complex** -/
theorem bal_cpx (g : Reaction T n → ℝ) (hg : ∀ s, ∑ r, (net T n).stoich s r * g r = 0) (c : cset T n) :
    (g (c, 0) - g (c, 1)) - (g (c, 2) - g (c, 3)) = 0 := by
  have h := test_sum (fun s => if s = .C c then 1 else 0) g
  simp only [hg, mul_zero, Finset.sum_const_zero] at h
  have e : ∀ c' : cset T n, enz c' ≠ .C c := fun c' => by unfold enz; split_ifs <;> simp
  rw [Finset.sum_eq_single c (fun c' _ hc => by simp [hc, e, lowF, highF]) (fun h => absurd (mem_univ _) h)] at h
  simp [e, lowF, highF] at h; linarith

/-- **the balance of a rung**: the net flux from the forms ≤ i to the forms > i -/
theorem bal_rung (g : Reaction T n → ℝ) (hg : ∀ s, ∑ r, (net T n).stoich s r * g r = 0) (t i : ℕ) (ht : t < T) (hi : i < n t) :
    (if t = 0 then 0 else atR g 0 t i 0 - atR g 1 t i 0) + (atR g 0 t i 1 - atR g 1 t i 1) + (atR g 0 t i 2 - atR g 1 t i 2) = 0 := by
  have h := test_sum (mk 0 0 (fun t' k => if t' = t ∧ k ≤ i then 1 else 0) (fun t' i' _ => if t' = t ∧ i' < i then 1 else 0)) g
  simp only [hg, mul_zero, Finset.sum_const_zero] at h
  have e : ∀ c : cset T n, ((g (c, 0) - g (c, 1)) * ((mk 0 0 (fun t' k => if t' = t ∧ k ≤ i then 1 else 0) (fun t' i' _ => if t' = t ∧ i' < i then 1 else 0) : Species T n → ℝ) (.C c) -
      mk 0 0 (fun t' k => if t' = t ∧ k ≤ i then 1 else 0) (fun t' i' _ => if t' = t ∧ i' < i then 1 else 0) (enz c) -
      mk 0 0 (fun t' k => if t' = t ∧ k ≤ i then 1 else 0) (fun t' i' _ => if t' = t ∧ i' < i then 1 else 0) (lowF c)) +
      (g (c, 2) - g (c, 3)) * (mk 0 0 (fun t' k => if t' = t ∧ k ≤ i then 1 else 0) (fun t' i' _ => if t' = t ∧ i' < i then 1 else 0) (enz c) +
      mk 0 0 (fun t' k => if t' = t ∧ k ≤ i then 1 else 0) (fun t' i' _ => if t' = t ∧ i' < i then 1 else 0) (highF c) -
      mk 0 0 (fun t' k => if t' = t ∧ k ≤ i then 1 else 0) (fun t' i' _ => if t' = t ∧ i' < i then 1 else 0) (.C c))) =
      (fun t' i' r => if t' = t then (if i' = i then -(atR g 0 t' i' r - atR g 1 t' i' r) else 0) else 0) c.1.1 c.1.2.1 c.1.2.2 := by
    intro c
    have h1 : zE n (fun t' k => if t' = t ∧ k ≤ i then (1 : ℝ) else 0) 0 0 c.1.1 c.1.2.2 = 0 := by
      unfold zE
      have h2 : ¬ (c.1.1 - 1 = t ∧ n (c.1.1 - 1) ≤ i) := by
        rintro ⟨e1, e2⟩; rw [e1] at e2; omega
      simp only [h2, ite_false, ite_self]
    simp only [mk_enz, h1, atR_eq]
    simp only [mk, lowF, highF]
    by_cases a : c.1.1 = t
    · by_cases b : c.1.2.1 = i
      · simp [a, b]
      · rcases Nat.lt_or_gt_of_ne b with b' | b'
        · simp [a, b, b', b'.le, Nat.succ_le_of_lt b']
        · simp [a, b, show ¬ c.1.2.1 < i by omega, show ¬ c.1.2.1 ≤ i by omega, show ¬ c.1.2.1 + 1 ≤ i by omega]
    · simp [a]
  rw [Finset.sum_congr rfl (fun c _ => e c), sum_cpx (fun t' i' r => if t' = t then (if i' = i then -(atR g 0 t' i' r - atR g 1 t' i' r) else 0) else 0)] at h
  rw [Finset.sum_eq_single t (fun t' _ h' => by simp [h']) (fun h' => absurd (mem_range.2 ht) h'),
    Finset.sum_eq_single i (fun i' _ h' => by simp [h']) (fun h' => absurd (mem_range.2 hi) h')] at h
  simp only [ite_true] at h
  split_ifs at h ⊢ <;> linarith

/-- **a conservation law**: ψ(C) = ψ(E) + ψ(low) = ψ(E) + ψ(high) -/
theorem law (ψ : Species T n → ℝ) (h1 : ∀ c, ψ (.C c) = ψ (enz c) + ψ (lowF c)) (h2 : ∀ c, ψ (.C c) = ψ (enz c) + ψ (highF c))
    (u : Species T n → ℝ) (y : Reaction T n → ℝ) (hu : ∀ s, u s = ∑ r, (net T n).stoich s r * y r) : ∑ s, ψ s * u s = 0 := by
  simp only [hu, test_sum]
  exact Finset.sum_eq_zero (fun c _ => by
    have a := h1 c; have b := h2 c
    rw [show ψ (.C c) - ψ (enz c) - ψ (lowF c) = 0 by linarith, show ψ (enz c) + ψ (highF c) - ψ (.C c) = 0 by linarith]; ring)

theorem sum_mk (d a b : ℝ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℝ) (u : Species T n → ℝ) :
    ∑ s, mk a b f g s * u s = a * u .K + b * u .P + (∑ t ∈ range T, ∑ k ∈ range (n t + 1), f t k * atF d u t k +
      ∑ t ∈ range T, ∑ i ∈ range (n t), ((if t = 0 then 0 else g t i 0 * atC d u t i 0) + g t i 1 * atC d u t i 1 + g t i 2 * atC d u t i 2)) := by
  rw [sum_species, ← sum_forms (fun t k => f t k * atF d u t k), ← sum_cpx (fun t i r => g t i r * atC d u t i r)]
  simp only [atF_eq, atC_eq, mk]
theorem atF_mul (x z : Species T n → ℝ) (t k : ℕ) : atF 0 (fun s => x s * z s) t k = atF 1 x t k * atF 0 z t k := by
  unfold atF; split_ifs <;> simp
theorem atC_mul (x z : Species T n → ℝ) (t i r : ℕ) : atC 0 (fun s => x s * z s) t i r = atC 1 x t i r * atC 0 z t i r := by
  unfold atC; split_ifs <;> simp

/-- the amount of the complexes in which E acts -/
theorem load_sum (x : Species T n → ℝ) (E : Species T n) :
    ∑ s ∈ (univ.filter (fun c => enz c = E)).image .C, x s = ∑ c, if enz c = E then x (.C c) else 0 := by
  rw [Finset.sum_image (fun a _ b _ h => by injection h), Finset.sum_filter]
theorem load_le (x : Species T n → ℝ) (E : Species T n) (W : ℝ) (hW : 0 < W) (hE : 0 < x E)
    (h : loading x E ((univ.filter (fun c => enz c = E)).image .C) ≤ 1 / W) (p : ℕ → ℕ → ℕ → Prop) [∀ t i r, Decidable (p t i r)]
    (hp : ∀ c : cset T n, enz c = E ↔ p c.1.1 c.1.2.1 c.1.2.2) :
    W * ∑ t ∈ range T, ∑ i ∈ range (n t), ((if t = 0 then 0 else if p t i 0 then atC 1 x t i 0 else 0) + (if p t i 1 then atC 1 x t i 1 else 0) +
      (if p t i 2 then atC 1 x t i 2 else 0)) ≤ x E := by
  rw [← sum_cpx (fun t i r => if p t i r then atC 1 x t i r else 0)]
  unfold loading at h
  rw [load_sum, div_le_div_iff₀ hE hW] at h
  rw [Finset.sum_congr rfl (fun c _ => by rw [atC_eq, ← if_congr (hp c) rfl rfl])]
  linarith
end

/-- W* ≥ 2 n_u - 1 for every tier -/
theorem Wst_ge (T : ℕ) (n : ℕ → ℕ) (hT : 3 ≤ T) (hn : ∀ u, 1 ≤ n u) (u : ℕ) (hu : u < T) : 2 * (n u : ℝ) - 1 ≤ Wst T n := by
  rcases (show T = 3 ∨ 4 ≤ T by omega) with rfl | h
  · exact H0_T3 (fun u => (n u : ℝ)) (fun u => Nat.one_le_cast.2 (hn u)) _ le_rfl u hu
  · exact H0_WstarT n hn T h u hu

/-- **Theorem S151, written out**: K, P and every top form but the last loaded at most 1/W* -/
theorem S151_net (T : ℕ) (n : ℕ → ℕ) (hT : 3 ≤ T) (hn : ∀ u, 1 ≤ n u) (k : Reaction T n → ℝ) (x : Species T n → ℝ)
    (hss : (net T n).PosSteadyState k x)
    (hload : ∀ E ∈ enzymes T n, loading x E ((univ.filter (fun c => enz c = E)).image .C) ≤ 1 / Wst T n) :
    StableSign ((net T n).jac k x) (net T n).rank := by
  obtain ⟨hk, hx, hst⟩ := hss
  have hWL : ∀ u < T, 2 * (n u : ℝ) - 1 ≤ Wst T n := Wst_ge T n hT hn
  have hWpos : 0 < Wst T n := by
    have h1 := hWL 0 (by omega)
    have h2 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
    linarith
  have hsafe := EL.Safe.safe_transfer n hn (Wst T n) T hT le_rfl
  generalize Wst T n = W at hload hWL hWpos hsafe
  obtain ⟨L, rfl⟩ : ∃ L, T = L + 1 := ⟨T - 1, by omega⟩
  rw [jac_eq]
  refine stable_of_kernel (net (L + 1) n) rev rev_rev lhs_rev x hx _ (fun r => ?_) hst ?_
  · exact mul_pos (hk r) (Finset.prod_pos (fun s _ => pow_pos (hx s) _))
  intro w hw hws z y h1 h2
  -- the tangent flux
  set g : Reaction (L + 1) n → ℝ := fun r => w r * ∑ t, ((net (L + 1) n).reactant r t : ℝ) * z t with hg
  have hgv : ∀ r, g r = w r * ((lhs r).map z).sum := by
    intro r; rw [← sum_count]; simp only [hg]; congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hroute : ∀ t i r, (⟨t, i, r⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ cset (L + 1) n →
      (∃ φ β : ℝ, 0 < φ ∧ 0 < β ∧ atR w 0 t i r - atR w 1 t i r = φ - β ∧
        atR g 0 t i r - atR g 1 t i r = (φ - β) * zE n (atF 0 z) (z .K) (z .P) t r + φ * atF 0 z t i - β * atF 0 z t (i + 1)) ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ atC 0 z t i r = (1 - θ) * atF 0 z t i + θ * atF 0 z t (i + 1) + zE n (atF 0 z) (z .K) (z .P) t r := by
    intro t i r hc
    let c : cset (L + 1) n := ⟨⟨t, i, r⟩, hc⟩
    have b1 := bal_cpx w hws c
    have b2 := bal_cpx g h1 c
    simp only [hgv] at b2
    simp [lhs] at b2
    rw [enz_eq 0 z c, low_eq 0 z c, high_eq 0 z c, ← atC_eq 0 z c] at b2
    have := route_step (w (c, 0)) (w (c, 1)) (w (c, 2)) (w (c, 3)) _ _ _ _ (hw _) (hw _) (hw _) (hw _) b1 b2
    have e0 : g (c, 0) = w (c, 0) * (zE n (atF 0 z) (z .K) (z .P) t r + atF 0 z t i) := by
      rw [hgv]; simp [lhs]; rw [enz_eq 0 z c, low_eq 0 z c]; exact Or.inl rfl
    have e1 : g (c, 1) = w (c, 1) * atC 0 z t i r := by
      rw [hgv]; simp [lhs]; exact Or.inl (atC_eq 0 z c).symm
    have a0 := atR_eq w 0 c; have a1 := atR_eq w 1 c; have a2 := atR_eq g 0 c; have a3 := atR_eq g 1 c
    simp only [c] at a0 a1 a2 a3 this e0 e1
    rw [a0, a1, a2, a3, e0, e1]; exact this
  have hu := fun (ψ : Species (L + 1) n → ℝ) a b => law ψ a b (fun s => x s * z s) y h2
  have hxF : ∀ t k, 0 < atF 1 x t k := fun t k => by unfold atF; split_ifs <;> first | exact hx _ | exact one_pos
  have hxC : ∀ t i r, 0 < atC 1 x t i r := fun t i r => by unfold atC; split_ifs <;> first | exact hx _ | exact one_pos
  have hr3 : ∀ c : cset (L + 1) n, c.1.2.2 < 3 ∧ (c.1.1 = 0 → c.1.2.2 ≠ 0) := fun c => (mem_cset.1 c.2).2.2
  obtain ⟨k1, k2, k3, k4⟩ := cascade_kernel L (by omega) n hn W hWpos hsafe hWL (atF 1 x) (atC 1 x) (x .K) (x .P) (atF 0 z) (atC 0 z) (z .K) (z .P)
    (fun t _ k _ => hxF t k) (fun t _ i _ r _ => hxC t i r)
    (by
      intro t ht i hi
      have r1 := bal_rung w hws t i (by omega) hi
      have r2 := bal_rung g h1 t i (by omega) hi
      obtain ⟨⟨φ1, β1, p1, q1, s1, u1⟩, -⟩ := hroute t i 1 (mem_cset.2 ⟨by omega, hi, by norm_num, by norm_num⟩)
      obtain ⟨⟨φ2, β2, p2, q2, s2, u2⟩, -⟩ := hroute t i 2 (mem_cset.2 ⟨by omega, hi, by norm_num, by norm_num⟩)
      rw [s1, s2] at r1; rw [u1, u2] at r2
      by_cases h : t = 0
      · simp only [h, ite_true] at r1 r2 ⊢
        obtain ⟨v, hv1, hv2⟩ := rung_step φ1 β1 0 0 φ2 β2 (z .K) (z .P) (z .P) (atF 0 z 0 i) (atF 0 z 0 (i + 1)) p1.le q1.le le_rfl le_rfl p2 q2
          (by linarith) (by simp only [zE] at r2; norm_num at r2; linarith)
        exact ⟨v, hv1, by rw [hv2]; ring⟩
      · obtain ⟨⟨φ0, β0, p0, q0, s0, u0⟩, -⟩ := hroute t i 0 (mem_cset.2 ⟨by omega, hi, by norm_num, fun h' => absurd h' h⟩)
        simp only [h, ite_false] at r1 r2 ⊢
        rw [s0] at r1; rw [u0] at r2
        exact rung_step φ0 β0 φ1 β1 φ2 β2 _ (z .K) (z .P) _ _ p0.le q0.le p1.le q1.le p2 q2 r1 (by simpa [zE] using r2))
    (fun t ht i hi r hr h0 => (hroute t i r (mem_cset.2 ⟨by omega, hi, hr, h0⟩)).2)
    (by
      intro t ht
      have hm : (⟨t, n t⟩ : Σ _ : ℕ, ℕ) ∈ fset (L + 1) n := mem_fset.2 ⟨by omega, le_rfl⟩
      have h := load_le x (.F ⟨_, hm⟩) W hWpos (hx _) (hload (.F ⟨_, hm⟩) (by simp [enzymes]; exact ht)) (fun t' _ r => r = 0 ∧ t' = t + 1) (by
        intro c
        obtain ⟨-, h0⟩ := hr3 c
        unfold enz
        constructor
        · intro h
          split_ifs at h with h3
          have := congrArg (fun s : Species (L + 1) n => match s with | .F p => p.1.1 | _ => 0) h
          simp at this
          exact ⟨h3, by have := fun h' => h0 h' h3; omega⟩
        · rintro ⟨h3, h4⟩
          rw [ite_eq_left h3]; congr 2; simp [h4])
      rw [← atF_eq 1 x ⟨_, hm⟩] at h
      refine le_trans (le_of_eq ?_) h
      have e : ∀ t' ∈ range (L + 1), ∑ i ∈ range (n t'), ((if t' = 0 then 0 else if (0 : ℕ) = 0 ∧ t' = t + 1 then atC 1 x t' i 0 else 0) +
          (if (1 : ℕ) = 0 ∧ t' = t + 1 then atC 1 x t' i 1 else 0) + (if (2 : ℕ) = 0 ∧ t' = t + 1 then atC 1 x t' i 2 else 0)) =
          if t' = t + 1 then ∑ i ∈ range (n t'), atC 1 x t' i 0 else 0 := by
        intro t' _
        by_cases b : t' = t + 1
        · subst b; simp
        · simp [b]
      rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' (range (L + 1)) (t + 1), ite_eq_left (mem_range.2 (by omega))])
    (by
      refine le_trans (le_of_eq ?_) (load_le x .K W hWpos (hx _) (hload .K (by simp [enzymes])) (fun _ _ r => r = 1) (by
        intro c; unfold enz; split_ifs with h3 h4
        · simp [h3]
        · simp [h4]
        · simp [h4]))
      simp)
    (by
      refine le_trans (le_of_eq ?_) (load_le x .P W hWpos (hx _) (hload .P (by simp [enzymes])) (fun _ _ r => r = 2) (by
        intro c
        obtain ⟨h5, -⟩ := hr3 c
        unfold enz; split_ifs with h3 h4
        · simp [h3]
        · simp [h4]
        · simp; omega))
      simp)
    (by
      intro t ht
      have h := hu (mk 0 0 (fun t' _ => if t' = t then 1 else 0) (fun t' _ r => (if t' = t then 1 else 0) + if r = 0 ∧ t' = t + 1 then 1 else 0))
        (fun c => by
          obtain ⟨h5, h6⟩ := hr3 c
          rw [mk_enz]; simp only [mk, lowF, zE]
          split_ifs <;> first | (exfalso; omega) | norm_num)
        (fun c => by
          obtain ⟨h5, h6⟩ := hr3 c
          rw [mk_enz]; simp only [mk, highF, zE]
          split_ifs <;> first | (exfalso; omega) | norm_num)
      rw [sum_mk 0] at h
      simp only [atF_mul, atC_mul, zero_mul, zero_add] at h
      have e1 : ∑ t' ∈ range (L + 1), ∑ k ∈ range (n t' + 1), (if t' = t then (1 : ℝ) else 0) * (atF 1 x t' k * atF 0 z t' k) =
          ∑ k ∈ range (n t + 1), atF 1 x t k * atF 0 z t k := by
        rw [Finset.sum_eq_single t (fun t' _ h' => by simp [h']) (fun h' => absurd (mem_range.2 (by omega)) h')]; simp
      have e2 : ∑ t' ∈ range (L + 1), ∑ i ∈ range (n t'), ((if t' = 0 then 0 else ((if t' = t then (1 : ℝ) else 0) + if (0 : ℕ) = 0 ∧ t' = t + 1 then 1 else 0) * (atC 1 x t' i 0 * atC 0 z t' i 0)) +
            ((if t' = t then 1 else 0) + if (1 : ℕ) = 0 ∧ t' = t + 1 then 1 else 0) * (atC 1 x t' i 1 * atC 0 z t' i 1) +
            ((if t' = t then 1 else 0) + if (2 : ℕ) = 0 ∧ t' = t + 1 then 1 else 0) * (atC 1 x t' i 2 * atC 0 z t' i 2)) =
          ∑ t' ∈ range (L + 1), (if t' = t then ∑ i ∈ range (n t'), ((if t' = 0 then 0 else atC 1 x t' i 0 * atC 0 z t' i 0) + atC 1 x t' i 1 * atC 0 z t' i 1 + atC 1 x t' i 2 * atC 0 z t' i 2) else 0) +
          ∑ t' ∈ range (L + 1), (if t' = t + 1 then ∑ i ∈ range (n t'), atC 1 x t' i 0 * atC 0 z t' i 0 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t' _ => ?_)
        by_cases a : t' = t
        · subst a; simp
        · by_cases b : t' = t + 1
          · subst b; simp
          · simp [a, b]
      simp only [true_and] at e2 h
      rw [e1, e2, Finset.sum_ite_eq' (range (L + 1)) t, Finset.sum_ite_eq' (range (L + 1)) (t + 1), ite_eq_left (mem_range.2 (by omega))] at h
      by_cases hL : t = L
      · rw [ite_eq_right (by rw [mem_range]; omega)] at h
        rw [ite_eq_left hL]; linarith
      · rw [ite_eq_left (mem_range.2 (by omega))] at h
        rw [ite_eq_right hL]; linarith)
    (by
      have h := hu (mk 1 0 (fun _ _ => 0) (fun _ _ r => if r = 1 then 1 else 0))
        (fun c => by rw [mk_enz]; simp only [mk, lowF, zE]; split_ifs <;> first | (exfalso; omega) | norm_num)
        (fun c => by rw [mk_enz]; simp only [mk, highF, zE]; split_ifs <;> first | (exfalso; omega) | norm_num)
      rw [sum_mk 0] at h
      simpa [atF_mul, atC_mul] using h)
    (by
      have h := hu (mk 0 1 (fun _ _ => 0) (fun _ _ r => if r = 2 then 1 else 0))
        (fun c => by obtain ⟨h5, -⟩ := hr3 c; rw [mk_enz]; simp only [mk, lowF, zE]; split_ifs <;> first | (exfalso; omega) | norm_num)
        (fun c => by obtain ⟨h5, -⟩ := hr3 c; rw [mk_enz]; simp only [mk, highF, zE]; split_ifs <;> first | (exfalso; omega) | norm_num)
      rw [sum_mk 0] at h
      simpa [atF_mul, atC_mul] using h)
  intro s
  cases s with
  | K => exact k1
  | P => exact k2
  | F p =>
    obtain ⟨⟨t, k⟩, hp⟩ := p
    obtain ⟨a, b⟩ := mem_fset.1 hp
    rw [← atF_eq 0 z]; exact k3 t (by omega) k b
  | C c =>
    obtain ⟨⟨t, i, r⟩, hc⟩ := c
    obtain ⟨a, b, c', d⟩ := mem_cset.1 hc
    rw [← atC_eq 0 z]; exact k4 t (by omega) i b r c' d

/-- **Theorem S151 for the cascade network** -/
theorem S151 : S151Statement cascade := fun T n hT hn k x hss hload => S151_net T n hT hn k x hss hload

end EL.Cascade
