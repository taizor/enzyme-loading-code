/-
**Theorem 5 for the network** (`EL.NSite.Theorem5`, `Theorem5_clamped`), and the unsafe side of Theorem 25 as an
  instability (`EL.Cascade.S54_unstable`).
-/
import EnzymeLoadingLean.NSite
import EnzymeLoadingLean.Sharp

set_option Elab.async false
set_option linter.unusedSimpArgs false

namespace EL.NSite
open Finset EL.Network EL.Cascade
open EL.Propag (zE)

section
variable (n : ℕ)

/-- the n-site cycle: the cascade network with one tier -/
abbrev Sp (n : ℕ) : Type := Species 1 (fun _ => n)
abbrev Rx (n : ℕ) : Type := Reaction 1 (fun _ => n)
/-- **the reversible distributive n-site cycle** with the kinase K and the phosphatase P -/
abbrev cycle (n : ℕ) : RNetwork (Sp n) (Rx n) := net 1 (fun _ => n)

theorem mc {i r : ℕ} (hi : i < n) (hr : r = 1 ∨ r = 2) : (⟨0, i, r⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ cset 1 (fun _ => n) :=
  mem_cset.2 ⟨one_pos, hi, by omega, by omega⟩

theorem facts {n : ℕ} (c : cset 1 (fun _ => n)) : c.1.1 = 0 ∧ (c.1.2.2 = 1 ∨ c.1.2.2 = 2) := by
  obtain ⟨⟨t, i, r⟩, hc⟩ := c
  obtain ⟨a, -, b, d⟩ := mem_cset.1 hc
  obtain rfl : t = 0 := by omega
  have := d rfl
  exact ⟨rfl, by show r = 1 ∨ r = 2; omega⟩

/-- the tangent equations: steps < |Δ| and complexes between the two forms of the rung -/
theorem tangent (w : Rx n → ℝ) (hw : ∀ r, 0 < w r) (hws : ∀ s, ∑ r, (cycle n).stoich s r * w r = 0) (z : Sp n → ℝ)
    (h1 : ∀ s, ∑ r, (cycle n).stoich s r * (w r * ∑ t, ((cycle n).reactant r t : ℝ) * z t) = 0) :
    (∀ i < n, atF 0 z 0 (i + 1) = atF 0 z 0 i ∨ |atF 0 z 0 (i + 1) - atF 0 z 0 i| < |z .K - z .P|) ∧
    (∀ i < n, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ atC 0 z 0 i 1 = z .K + ((1 - θ) * atF 0 z 0 i + θ * atF 0 z 0 (i + 1))) ∧
    (∀ i < n, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ atC 0 z 0 i 2 = z .P + ((1 - θ) * atF 0 z 0 i + θ * atF 0 z 0 (i + 1))) := by
  set g : Rx n → ℝ := fun r => w r * ∑ t, ((cycle n).reactant r t : ℝ) * z t with hg
  have hgv : ∀ r, g r = w r * ((lhs r).map z).sum := by
    intro r; rw [← sum_count]; simp only [hg]; congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hroute : ∀ i r, (⟨0, i, r⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ cset 1 (fun _ => n) →
      (∃ φ β : ℝ, 0 < φ ∧ 0 < β ∧ atR w 0 0 i r - atR w 1 0 i r = φ - β ∧
        atR g 0 0 i r - atR g 1 0 i r = (φ - β) * zE (fun _ => n) (atF 0 z) (z .K) (z .P) 0 r + φ * atF 0 z 0 i - β * atF 0 z 0 (i + 1)) ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ atC 0 z 0 i r = (1 - θ) * atF 0 z 0 i + θ * atF 0 z 0 (i + 1) + zE (fun _ => n) (atF 0 z) (z .K) (z .P) 0 r := by
    intro i r hc
    let c : cset 1 (fun _ => n) := ⟨⟨0, i, r⟩, hc⟩
    have b1 := bal_cpx w hws c
    have b2 := bal_cpx g h1 c
    simp only [hgv] at b2
    simp [lhs] at b2
    rw [enz_eq 0 z c, low_eq 0 z c, high_eq 0 z c, ← atC_eq 0 z c] at b2
    have := route_step (w (c, 0)) (w (c, 1)) (w (c, 2)) (w (c, 3)) _ _ _ _ (hw _) (hw _) (hw _) (hw _) b1 b2
    have e0 : g (c, 0) = w (c, 0) * (zE (fun _ => n) (atF 0 z) (z .K) (z .P) 0 r + atF 0 z 0 i) := by
      rw [hgv]; simp [lhs]; rw [enz_eq 0 z c, low_eq 0 z c]; exact Or.inl rfl
    have e1 : g (c, 1) = w (c, 1) * atC 0 z 0 i r := by
      rw [hgv]; simp [lhs]; exact Or.inl (atC_eq 0 z c).symm
    have a0 := atR_eq w 0 c; have a1 := atR_eq w 1 c; have a2 := atR_eq g 0 c; have a3 := atR_eq g 1 c
    simp only [c] at a0 a1 a2 a3 this e0 e1
    rw [a0, a1, a2, a3, e0, e1]; exact this
  have e1 : zE (fun _ => n) (atF 0 z) (z .K) (z .P) 0 1 = z .K := by simp [zE]
  have e2 : zE (fun _ => n) (atF 0 z) (z .K) (z .P) 0 2 = z .P := by simp [zE]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have r1 := bal_rung w hws 0 i one_pos hi
    have r2 := bal_rung g h1 0 i one_pos hi
    obtain ⟨⟨φ1, β1, p1, q1, s1, u1⟩, -⟩ := hroute i 1 (mc n hi (Or.inl rfl))
    obtain ⟨⟨φ2, β2, p2, q2, s2, u2⟩, -⟩ := hroute i 2 (mc n hi (Or.inr rfl))
    rw [s1, s2] at r1; rw [u1, u2, e1, e2] at r2
    simp only [ite_true, zero_add] at r1 r2
    have hD : 0 < φ1 + φ2 := by linarith
    have key : (φ1 + φ2) * (atF 0 z 0 (i + 1) - atF 0 z 0 i) = (φ1 - β1) * (z .K - z .P) := by
      have e : φ2 = β1 + β2 - φ1 := by linarith
      subst e; linear_combination -r2
    by_cases hΔ : z .K - z .P = 0
    · left
      rw [hΔ, mul_zero] at key
      have := (mul_eq_zero.1 key).resolve_left hD.ne'; linarith
    · right
      have h3 : (φ1 + φ2) * |atF 0 z 0 (i + 1) - atF 0 z 0 i| = |φ1 - β1| * |z .K - z .P| := by
        rw [← abs_mul, ← key, abs_mul, abs_of_pos hD]
      have h4 : |φ1 - β1| < φ1 + φ2 := abs_lt.2 ⟨by linarith, by linarith⟩
      have h5 : 0 < |z .K - z .P| := abs_pos.2 hΔ
      have h6 := mul_lt_mul_of_pos_right h4 h5
      rw [← h3] at h6
      exact lt_of_mul_lt_mul_left h6 hD.le
  · obtain ⟨-, θ, h1, h2, h3⟩ := hroute i 1 (mc n hi (Or.inl rfl))
    exact ⟨θ, h1, h2, by rw [h3, e1]; ring⟩
  · obtain ⟨-, θ, h1, h2, h3⟩ := hroute i 2 (mc n hi (Or.inr rfl))
    exact ⟨θ, h1, h2, by rw [h3, e2]; ring⟩

/-- the three laws, for u in the range of S -/
theorem laws (u : Sp n → ℝ) (y : Rx n → ℝ) (hu : ∀ s, u s = ∑ r, (cycle n).stoich s r * y r) :
    (u .K + ∑ i ∈ range n, atC 0 u 0 i 1 = 0) ∧ (u .P + ∑ i ∈ range n, atC 0 u 0 i 2 = 0) ∧
    (∑ k ∈ range (n + 1), atF 0 u 0 k + ∑ i ∈ range n, (atC 0 u 0 i 1 + atC 0 u 0 i 2) = 0) := by
  have hr3 : ∀ c : cset 1 (fun _ => n), c.1.2.2 = 1 ∨ c.1.2.2 = 2 := fun c => (facts c).2
  refine ⟨?_, ?_, ?_⟩
  · have h := law (mk 1 0 (fun _ _ => 0) (fun _ _ r => if r = 1 then 1 else 0))
      (fun c => by rw [mk_enz]; simp only [EL.Cascade.mk, lowF, zE]; rcases hr3 c with h | h <;> simp [h])
      (fun c => by rw [mk_enz]; simp only [EL.Cascade.mk, highF, zE]; rcases hr3 c with h | h <;> simp [h]) u y hu
    rw [sum_mk 0] at h; simpa using h
  · have h := law (mk 0 1 (fun _ _ => 0) (fun _ _ r => if r = 2 then 1 else 0))
      (fun c => by rw [mk_enz]; simp only [EL.Cascade.mk, lowF, zE]; rcases hr3 c with h | h <;> simp [h])
      (fun c => by rw [mk_enz]; simp only [EL.Cascade.mk, highF, zE]; rcases hr3 c with h | h <;> simp [h]) u y hu
    rw [sum_mk 0] at h; simpa using h
  · have h := law (mk 0 0 (fun _ _ => 1) (fun _ _ _ => 1))
      (fun c => by rw [mk_enz]; simp only [EL.Cascade.mk, lowF, zE]; rcases hr3 c with h | h <;> simp [h])
      (fun c => by rw [mk_enz]; simp only [EL.Cascade.mk, highF, zE]; rcases hr3 c with h | h <;> simp [h]) u y hu
    rw [sum_mk 0] at h; simpa using h

/-- the loadings on ℕ -/
theorem load (x : Sp n → ℝ) (hx : ∀ s, 0 < x s) (E : Sp n) (r : ℕ) (hr : r = 1 ∨ r = 2) (hE : ∀ c : cset 1 (fun _ => n), enz c = E ↔ c.1.2.2 = r)
    (h : ((n : ℝ) - 1) * loading x E ((univ.filter (fun c => enz c = E)).image .C) ≤ 1) : ((n : ℝ) - 1) * ∑ i ∈ range n, atC 1 x 0 i r ≤ x E := by
  have e : ∑ s ∈ (univ.filter (fun c => enz c = E)).image .C, x s = ∑ i ∈ range n, atC 1 x 0 i r := by
    rw [load_sum, Finset.sum_congr rfl (fun c _ => by rw [if_congr (hE c) rfl rfl, ← atC_eq 1 x c]),
      sum_cpx (fun t i r' => if r' = r then atC 1 x t i r' else 0)]
    rcases hr with rfl | rfl <;> simp
  unfold loading at h
  rw [e, ← mul_div_assoc, div_le_one (hx E)] at h
  exact h

theorem enzK (c : cset 1 (fun _ => n)) : enz c = .K ↔ c.1.2.2 = 1 := by
  unfold enz; rcases (facts c).2 with h | h <;> simp [h]
theorem enzP (c : cset 1 (fun _ => n)) : enz c = .P ↔ c.1.2.2 = 2 := by
  unfold enz; rcases (facts c).2 with h | h <;> simp [h]

/-- **the safe side of Theorem 5** (n ≥ 1; for n = 1 every loading is safe) -/
theorem safe (hn : 1 ≤ n) (k : Rx n → ℝ) (x : Sp n → ℝ) (hss : (cycle n).PosSteadyState k x)
    (hload : ∀ E ∈ enzymes 1 (fun _ => n), ((n : ℝ) - 1) * loading x E ((univ.filter (fun c => enz c = E)).image .C) ≤ 1) :
    StableSign ((cycle n).jac k x) (cycle n).rank := by
  obtain ⟨hk, hx, hst⟩ := hss
  rw [jac_eq]
  refine stable_of_kernel (cycle n) rev rev_rev lhs_rev x hx _ (fun r => ?_) hst ?_
  · exact mul_pos (hk r) (Finset.prod_pos (fun s _ => pow_pos (hx s) _))
  intro w hw hws z y h1 h2
  obtain ⟨hstep, c1, c2⟩ := tangent n w hw hws z h1
  obtain ⟨l1, l2, l3⟩ := laws n (fun s => x s * z s) y h2
  have c1' : ∀ i, ∃ θ : ℝ, i < n → 0 ≤ θ ∧ θ ≤ 1 ∧ atC 0 z 0 i 1 = z .K + ((1 - θ) * atF 0 z 0 i + θ * atF 0 z 0 (i + 1)) := fun i => by
    by_cases hi : i < n
    · obtain ⟨θ, h⟩ := c1 i hi; exact ⟨θ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  have c2' : ∀ i, ∃ θ : ℝ, i < n → 0 ≤ θ ∧ θ ≤ 1 ∧ atC 0 z 0 i 2 = z .P + ((1 - θ) * atF 0 z 0 i + θ * atF 0 z 0 (i + 1)) := fun i => by
    by_cases hi : i < n
    · obtain ⟨θ, h⟩ := c2 i hi; exact ⟨θ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose θ1 hθ1 using c1'
  choose θ2 hθ2 using c2'
  have hxF : ∀ t k, 0 < atF 1 x t k := fun t k => by unfold atF; split_ifs <;> first | exact hx _ | exact one_pos
  have hxC : ∀ t i r, 0 < atC 1 x t i r := fun t i r => by unfold atC; split_ifs <;> first | exact hx _ | exact one_pos
  simp only [atF_mul, atC_mul] at l1 l2 l3
  have e1 : ∑ i ∈ range n, atC 1 x 0 i 1 * atC 0 z 0 i 1 = ∑ i ∈ range n, atC 1 x 0 i 1 * (z .K + ((1 - θ1 i) * atF 0 z 0 i + θ1 i * atF 0 z 0 (i + 1))) :=
    Finset.sum_congr rfl (fun i hi => by rw [(hθ1 i (mem_range.1 hi)).2.2])
  have e2 : ∑ i ∈ range n, atC 1 x 0 i 2 * atC 0 z 0 i 2 = ∑ i ∈ range n, atC 1 x 0 i 2 * (z .P + ((1 - θ2 i) * atF 0 z 0 i + θ2 i * atF 0 z 0 (i + 1))) :=
    Finset.sum_congr rfl (fun i hi => by rw [(hθ2 i (mem_range.1 hi)).2.2])
  rw [Finset.sum_add_distrib, e1, e2, ← add_assoc] at l3
  rw [e1] at l1; rw [e2] at l2
  obtain ⟨z1, z2, z3⟩ := cycle_kernel n hn (atF 0 z 0) (z .K) (z .P) hstep (atF 1 x 0) (fun i => atC 1 x 0 i 1) (fun i => atC 1 x 0 i 2)
    (fun i => (1 - θ1 i) * atF 0 z 0 i + θ1 i * atF 0 z 0 (i + 1)) (fun i => (1 - θ2 i) * atF 0 z 0 i + θ2 i * atF 0 z 0 (i + 1)) (x .K) (x .P)
    (fun k _ => hxF 0 k) (fun i _ => hxC 0 i 1) (fun i _ => hxC 0 i 2) (hx _) (hx _)
    (fun i hi => ⟨θ1 i, (hθ1 i hi).1, (hθ1 i hi).2.1, rfl⟩) (fun i hi => ⟨θ2 i, (hθ2 i hi).1, (hθ2 i hi).2.1, rfl⟩)
    (load n x hx .K 1 (Or.inl rfl) (enzK n) (hload _ (by simp [enzymes]))) (load n x hx .P 2 (Or.inr rfl) (enzP n) (hload _ (by simp [enzymes]))) l3 l2 l1
  intro s
  cases s with
  | K => exact z1
  | P => exact z2
  | F p =>
    obtain ⟨⟨t, k⟩, hp⟩ := p
    obtain ⟨a, b⟩ := mem_fset.1 hp
    obtain rfl : t = 0 := by omega
    rw [← atF_eq 0 z]; exact z3 k b
  | C c =>
    obtain ⟨⟨t, i, r⟩, hc⟩ := c
    obtain ⟨a, b, c', d⟩ := mem_cset.1 hc
    obtain rfl : t = 0 := by omega
    rw [← atC_eq 0 z]
    rcases (show r = 1 ∨ r = 2 by have := d rfl; omega) with rfl | rfl
    · show atC 0 z 0 i 1 = 0
      rw [(hθ1 i b).2.2, z1, z3 i b.le, z3 (i + 1) b]; ring
    · show atC 0 z 0 i 2 = 0
      rw [(hθ2 i b).2.2, z2, z3 i b.le, z3 (i + 1) b]; ring

/-- **the unsafe side**: for W < n - 1 some state with both loadings < 1/W has the wrong sign -/
theorem unsafe_side (hn : 2 ≤ n) (W : ℝ) (hW : 0 < W) (hWn : W < (n : ℝ) - 1) :
    ∃ (k : Rx n → ℝ) (x : Sp n → ℝ), (cycle n).PosSteadyState k x ∧ x ∈ Om 1 (fun _ => n) W ∧
      (-1 : ℝ) ^ (cycle n).rank * er ((cycle n).jac k x) (cycle n).rank < 0 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- z_K = 1, z_P = -1, the forms run from l to -l with W + 1 < l < n
  let l : ℝ := (W + 1 + n) / 2
  have l1 : W + 1 < l := by simp only [l]; linarith
  have l2 : l < n := by simp only [l]; linarith
  let κ : ℝ := l / n
  have k0 : 0 < κ := div_pos (by linarith) hnR
  have k1 : κ < 1 := (div_lt_one hnR).2 l2
  have kn : κ * n = l := div_mul_cancel₀ _ hnR.ne'
  let zf : ℕ → ℕ → ℝ := fun _ k => l - 2 * κ * k
  obtain ⟨μ, m0, m1, m2⟩ : ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ 2 * μ < l - (W + 1) := by
    refine ⟨min (1 / 2) ((l - (W + 1)) / 4), lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have := min_le_right (1 / 2 : ℝ) ((l - (W + 1)) / 4); linarith
  have m3 : 2 * κ * μ < l - (W + 1) := by nlinarith
  let θ : ℕ → ℝ := fun r => if r = 1 then 1 - μ else μ
  have hθ0 : ∀ r, 0 < θ r := fun r => by simp only [θ]; split_ifs <;> linarith
  have hθ1 : ∀ r, θ r < 1 := fun r => by simp only [θ]; split_ifs <;> linarith
  let J : ℕ → ℝ := fun r => if r = 1 then -κ else κ
  let e : ℕ → ℝ := fun r => if r = 1 then 1 else -1
  have hJ : ∀ r, |J r| < 1 := fun r => by simp only [J]; split_ifs <;> [rw [abs_neg, abs_of_pos k0]; rw [abs_of_pos k0]] <;> exact k1
  have hfl : ∀ c : cset 1 (fun _ => n), ∃ f1 b1 f2 b2 : ℝ, 0 < f1 ∧ 0 < b1 ∧ 0 < f2 ∧ 0 < b2 ∧ f1 - b1 = J c.1.2.2 ∧ f2 - b2 = J c.1.2.2 ∧ _ ∧ _ :=
    fun c => route_flux (J c.1.2.2) 1 (θ c.1.2.2) (e c.1.2.2) (zf 0 c.1.2.1) (zf 0 (c.1.2.1 + 1)) (hJ _) (hθ0 _) (hθ1 _)
  choose f1 b1 f2 b2 p1 q1 p2 q2 s1 s2 t1 t2 using hfl
  let w : Rx n → ℝ := fun r => ![f1 r.1, b1 r.1, f2 r.1, b2 r.1] r.2
  have hw : ∀ r, 0 < w r := by
    rintro ⟨c, j⟩
    fin_cases j
    · exact p1 c
    · exact q1 c
    · exact p2 c
    · exact q2 c
  have hr3 : ∀ c : cset 1 (fun _ => n), c.1.2.2 = 1 ∨ c.1.2.2 = 2 := fun c => (facts c).2
  let zc : ℕ → ℕ → ℝ := fun i r => e r + ((1 - θ r) * zf 0 i + θ r * zf 0 (i + 1))
  let z : Sp n → ℝ := mk 1 (-1) zf (fun _ i r => zc i r)
  have ez : ∀ c : cset 1 (fun _ => n), z (enz c) = e c.1.2.2 := fun c => by
    refine (mk_enz _ _ _ _ c).trans ?_
    rcases hr3 c with h | h <;> simp [zE, e, h]
  have hws : ∀ s, ∑ r, (cycle n).stoich s r * w r = 0 :=
    bal_of w (fun _ _ r => J r) (fun c => s1 c) (fun c => s2 c) (fun t ht i _ => by
      obtain rfl : t = 0 := by omega
      simp [J])
  have hz1 : ∀ s, ∑ r, (cycle n).stoich s r * (w r * ∑ t, ((cycle n).reactant r t : ℝ) * z t) = 0 := by
    have hgv : ∀ r, w r * ∑ t, ((cycle n).reactant r t : ℝ) * z t = w r * ((lhs r).map z).sum := by
      intro r; rw [← sum_count]; congr 1
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    simp only [hgv]
    refine bal_of _ (fun _ i r => J r * e r + (1 + J r) / 2 * zf 0 i - (1 - J r) / 2 * zf 0 (i + 1)) (fun c => ?_) (fun c => ?_) (fun t ht i hi => ?_)
    · rw [← t1 c]; simp [lhs, ez, w]
      have h0 : z (lowF c) = zf 0 c.1.2.1 := rfl
      have h3 : z (.C c) = zc c.1.2.1 c.1.2.2 := rfl
      rw [h0, h3]
    · rw [← t2 c]; simp [lhs, ez, w]
      have h0 : z (highF c) = zf 0 (c.1.2.1 + 1) := rfl
      have h3 : z (.C c) = zc c.1.2.1 c.1.2.2 := rfl
      rw [h0, h3]
    · obtain rfl : t = 0 := by omega
      simp only [J, e, zf]; norm_num; ring
  have hex : ∃ x ∈ Om 1 (fun _ => n) W, (fun s => x s * z s) ∈ Rg 1 (fun _ => n) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ψ, hR, hneg⟩ := separate z (Rg 1 (fun _ => n)) (Om 1 (fun _ => n) W) (Om_convex W) (Om_open W) hcon
    obtain ⟨y, hy⟩ := ann_forms ψ hR 0 one_pos
    have fF : ∀ k ≤ n, y * zf 0 k ≤ 0 := by
      intro k hk
      have := dir_free W hW z ψ hneg (.F ⟨⟨0, k⟩, mem_fset.2 ⟨one_pos, hk⟩⟩) (fun c => by simp)
      rwa [hy k hk] at this
    have y0 : y = 0 := two_zero y (zf 0 0) (zf 0 n) (fF 0 (Nat.zero_le _)) (fF n le_rfl) (by
      have e1 : zf 0 0 = l := by simp [zf]
      have e2 : zf 0 n = -l := by simp only [zf]; linear_combination (-2) * kn
      rw [e1, e2]; nlinarith)
    have fK : ψ (Pi.single .K 1) ≤ 0 := by
      have := dir_free W hW z ψ hneg .K (fun c => by simp)
      simpa [z, EL.Cascade.mk] using this
    have fP : 0 ≤ ψ (Pi.single .P 1) := by
      have := dir_free W hW z ψ hneg .P (fun c => by simp)
      have e3 : z .P = -1 := rfl
      rw [e3] at this; linarith
    have fC : ∀ i r (hc : (⟨0, i, r⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ cset 1 (fun _ => n)) (E : Sp n), enz ⟨⟨0, i, r⟩, hc⟩ = E →
        ψ (Pi.single E 1) * zc i r + W * (ψ (Pi.single E 1) * e r) ≤ 0 := by
      intro i r hc E hE
      have h1 := dir_cpx W hW z ψ hneg ⟨⟨0, i, r⟩, hc⟩
      have h2 : ψ (Pi.single (lowF ⟨⟨0, i, r⟩, hc⟩) 1) = y := hy i (mem_cset.1 hc).2.1.le
      rw [(ann ψ hR ⟨⟨0, i, r⟩, hc⟩).1, h2, y0, add_zero, ez, hE] at h1
      exact h1
    have yK : ψ (Pi.single .K 1) = 0 := by
      have hc := mc n (show n - 1 < n by omega) (Or.inl rfl)
      have h1 := fC (n - 1) 1 hc .K ((enzK n _).2 rfl)
      have e1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have e2 : zc (n - 1) 1 = 1 + (-l + 2 * κ * μ) := by
        simp only [zc, e, θ, zf, ite_true]; push_cast; rw [e1]; linear_combination (-2) * kn
      rw [e2] at h1; simp only [e, ite_true] at h1
      nlinarith
    have yP : ψ (Pi.single .P 1) = 0 := by
      have hc := mc n (show 0 < n by omega) (Or.inr rfl)
      have h1 := fC 0 2 hc .P ((enzP n _).2 rfl)
      have e2 : zc 0 2 = -1 + (l - 2 * κ * μ) := by
        simp only [zc, e, θ, zf]; norm_num; ring
      rw [e2] at h1; simp only [e] at h1; norm_num at h1
      nlinarith
    have hall : ∀ s, ψ (Pi.single s 1) = 0 := by
      have hF : ∀ p, ψ (Pi.single (.F p) 1) = 0 := by
        rintro ⟨⟨t, k⟩, hq⟩
        obtain ⟨a, b'⟩ := mem_fset.1 hq
        obtain rfl : t = 0 := by omega
        rw [hy k b', y0]
      intro s
      cases s with
      | K => exact yK
      | P => exact yP
      | F q => exact hF q
      | C c =>
        rw [(ann ψ hR c).1]
        have h1 : ψ (Pi.single (lowF c) 1) = 0 := hF _
        rcases hr3 c with h | h
        · rw [(enzK n c).2 h, h1, yK, add_zero]
        · rw [(enzP n c).2 h, h1, yP, add_zero]
    obtain ⟨x, hx⟩ := Om_nonempty (T := 1) (n := fun _ => n) W hW
    have := hneg x hx
    rw [fun_eq] at this
    simp [hall] at this
  obtain ⟨x0, hx0, y0, hy0⟩ := hex
  have hrate : ∀ x : Sp n → ℝ, (∀ s, 0 < x s) → ∃ k : Rx n → ℝ, (∀ r, 0 < k r) ∧ (cycle n).rate k x = w := by
    intro x hx
    have hprod : ∀ r, 0 < ∏ s, x s ^ (cycle n).reactant r s := fun r => Finset.prod_pos (fun s _ => pow_pos (hx s) _)
    exact ⟨fun r => w r / ∏ s, x s ^ (cycle n).reactant r s, fun r => div_pos (hw r) (hprod r), by
      ext r; unfold RNetwork.rate; exact div_mul_cancel₀ _ (hprod r).ne'⟩
  obtain ⟨x1, hx1⟩ := Om_nonempty (T := 1) (n := fun _ => n) n hnR
  obtain ⟨k1, hk1, hr1⟩ := hrate x1 hx1.1
  have st1 := safe n (by omega) k1 x1 ⟨hk1, hx1.1, by rw [hr1]; exact hws⟩ (fun E hE => by
    have h1 := hx1.2 E hE
    have h2 : 0 ≤ ∑ s ∈ (univ.filter (fun c => enz c = E)).image .C, x1 s := Finset.sum_nonneg (fun s _ => (hx1.1 s).le)
    unfold loading
    rw [← mul_div_assoc, div_le_one (hx1.1 E)]; linarith)
  rw [jac_eq, hr1] at st1
  obtain ⟨x, hxO, hxp, hxn⟩ := exists_negative (cycle n) w x1 st1 (Om 1 (fun _ => n) W) (Om_open W) x0 hx0 hx0.1 z y0 hz1
    (fun s => (congrFun hy0 s).symm) ⟨.K, by simp [z, EL.Cascade.mk]⟩
  obtain ⟨k, hk, hr⟩ := hrate x hxp
  exact ⟨k, x, ⟨hk, hxp, by rw [hr]; exact hws⟩, hxO, by rw [jac_eq, hr]; exact hxn⟩
end

/-- states of Om have loadings ≤ λ for λ W > 1 -/
theorem Om_load {T : ℕ} {m : ℕ → ℕ} (W lam : ℝ) (hl : 0 < lam) (hWl : 1 < W * lam) (x : Species T m → ℝ) (hx : x ∈ Om T m W) :
    LoadingLE cascade T m x lam := by
  have key : ∀ E ∈ enzymes T m, loading x E ((univ.filter (fun c => enz c = E)).image .C) ≤ lam := fun E hE => by
    have a := hx.2 E hE
    have b : 0 ≤ ∑ s ∈ (univ.filter (fun c => enz c = E)).image .C, x s := Finset.sum_nonneg (fun s _ => (hx.1 s).le)
    unfold loading
    rw [div_le_iff₀ (hx.1 E)]
    nlinarith [mul_le_mul_of_nonneg_left a.le hl.le, mul_le_mul_of_nonneg_right hWl.le b]
  exact key

/-- **Theorem 5**: for n ≥ 2 the safe loading of the n-site cycle is exactly 1/(n-1); above it there are states with a positive real
eigenvalue -/
theorem Theorem5 (n : ℕ) (hn : 2 ≤ n) :
    (∀ (k : Rx n → ℝ) (x : Sp n → ℝ), (cycle n).PosSteadyState k x → LoadingLE cascade 1 (fun _ => n) x (1 / ((n : ℝ) - 1)) →
      StableSign ((cycle n).jac k x) (cycle n).rank) ∧
    (∀ lam : ℝ, 1 / ((n : ℝ) - 1) < lam → ∃ (k : Rx n → ℝ) (x : Sp n → ℝ), (cycle n).PosSteadyState k x ∧
      LoadingLE cascade 1 (fun _ => n) x lam ∧ ∃ μ : ℝ, 0 < μ ∧ ∃ v : Sp n → ℝ, v ≠ 0 ∧ ((cycle n).jac k x).mulVec v = μ • v) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨fun k x hss hl => safe n (by omega) k x hss (fun E hE => ?_), fun lam hlam => ?_⟩
  · have h : loading x E ((univ.filter (fun c => enz c = E)).image .C) ≤ 1 / ((n : ℝ) - 1) := hl E hE
    rw [le_div_iff₀ hn1] at h; linarith
  · have hl : 0 < lam := (one_div_pos.2 hn1).trans hlam
    obtain ⟨W, w1, w2⟩ := exists_between ((one_div_lt hn1 hl).1 hlam)
    have hW : 0 < W := (one_div_pos.2 hl).trans w1
    obtain ⟨k, x, h1, h2, h3⟩ := unsafe_side n hn W hW w2
    refine ⟨k, x, h1, Om_load W lam hl (by rw [div_lt_iff₀ hl] at w1; exact w1) x h2, ?_⟩
    rw [jac_eq] at h3 ⊢
    exact unstable_of_neg (cycle n) _ x h3

/-! ### the kinase clamped -/

/-- the n-site cycle with the amount of K held fixed: K is absorbed into the rates -/
def clamped (n : ℕ) : RNetwork {s : Sp n // s ≠ .K} (Rx n) := ⟨fun r s => (cycle n).reactant r s, fun r s => (cycle n).product r s⟩

/-- **Theorem 5, last sentence**: with the kinase clamped, a phosphatase loading ≤ 1/(n-1) is enough -/
theorem Theorem5_clamped (n : ℕ) (hn : 1 ≤ n) (k : Rx n → ℝ) (x : {s : Sp n // s ≠ .K} → ℝ) (hss : (clamped n).PosSteadyState k x)
    (hload : ((n : ℝ) - 1) * ((∑ c : cset 1 (fun _ => n), if enz c = .P then x ⟨.C c, by simp⟩ else 0) / x ⟨.P, by simp⟩) ≤ 1) :
    StableSign ((clamped n).jac k x) (clamped n).rank := by
  obtain ⟨hk, hx, hst⟩ := hss
  rw [jac_eq]
  refine stable_of_kernel (clamped n) rev rev_rev (fun r => by ext s; exact congrFun (lhs_rev r) s.1) x hx _ (fun r => ?_) hst ?_
  · exact mul_pos (hk r) (Finset.prod_pos (fun s _ => pow_pos (hx s) _))
  intro w hw hws z y h1 h2
  -- the row of K follows from the law of K
  have rowK : ∀ g : Rx n → ℝ, (∀ s : {s : Sp n // s ≠ .K}, ∑ r, (clamped n).stoich s r * g r = 0) → ∀ s, ∑ r, (cycle n).stoich s r * g r = 0 := by
    intro g hg s
    have hg' : ∀ s, s ≠ .K → ∑ r, (cycle n).stoich s r * g r = 0 := fun s hs => hg ⟨s, hs⟩
    by_cases hs : s = .K
    · subst hs
      have h := (laws n (fun s => ∑ r, (cycle n).stoich s r * g r) g (fun _ => rfl)).1
      have h0 : ∀ i ∈ range n, atC 0 (fun s => ∑ r, (cycle n).stoich s r * g r) 0 i 1 = 0 := fun i _ => by
        unfold atC; split_ifs
        · exact hg' _ (by simp)
        · rfl
      rw [Finset.sum_eq_zero h0, add_zero] at h; exact h
    · exact hg' s hs
  let Z : Sp n → ℝ := fun s => if h : s ≠ .K then z ⟨s, h⟩ else 0
  let X : Sp n → ℝ := fun s => if h : s ≠ .K then x ⟨s, h⟩ else 1
  have ZK : Z .K = 0 := by simp [Z]
  have hX : ∀ s, 0 < X s := fun s => by simp only [X]; split_ifs <;> first | exact hx _ | exact one_pos
  have hsum : ∀ r, ∑ t, ((cycle n).reactant r t : ℝ) * Z t = ∑ t, ((clamped n).reactant r t : ℝ) * z t := by
    intro r
    have e1 : ∑ t, ((clamped n).reactant r t : ℝ) * z t = ∑ t : {s : Sp n // s ≠ .K}, ((cycle n).reactant r t.1 : ℝ) * Z t.1 :=
      Finset.sum_congr rfl (fun t _ => by simp only [Z, dite_eq_left t.2]; rfl)
    rw [e1, ← Finset.sum_subtype (univ.filter (fun s : Sp n => s ≠ .K)) (by simp) (fun t => ((cycle n).reactant r t : ℝ) * Z t)]
    exact (Finset.sum_filter_of_ne (p := fun s : Sp n => s ≠ .K) (fun s _ hs (h : s = .K) => hs (by rw [h, ZK, mul_zero]))).symm
  obtain ⟨hstep, c1, c2⟩ := tangent n w hw (rowK w hws) Z (rowK _ (fun s => by simp only [hsum]; exact h1 s))
  have hXZ : ∀ s, s ≠ .K → X s * Z s = ∑ r, (cycle n).stoich s r * y r := fun s hs => by
    simp only [X, Z, dite_eq_left hs]; exact h2 ⟨s, hs⟩
  obtain ⟨-, l2, l3⟩ := laws n (fun s => ∑ r, (cycle n).stoich s r * y r) y (fun _ => rfl)
  have aF : ∀ k, atF 0 (fun s => ∑ r, (cycle n).stoich s r * y r) 0 k = atF 1 X 0 k * atF 0 Z 0 k := fun k => by
    rw [← atF_mul]; unfold atF; split_ifs
    · exact (hXZ _ (by simp)).symm
    · rfl
  have aC : ∀ i r, atC 0 (fun s => ∑ r, (cycle n).stoich s r * y r) 0 i r = atC 1 X 0 i r * atC 0 Z 0 i r := fun i r => by
    rw [← atC_mul]; unfold atC; split_ifs
    · exact (hXZ _ (by simp)).symm
    · rfl
  simp only [aF, aC] at l2 l3
  rw [← hXZ .P (by simp)] at l2
  have c1' : ∀ i, ∃ θ : ℝ, i < n → 0 ≤ θ ∧ θ ≤ 1 ∧ atC 0 Z 0 i 1 = Z .K + ((1 - θ) * atF 0 Z 0 i + θ * atF 0 Z 0 (i + 1)) := fun i => by
    by_cases hi : i < n
    · obtain ⟨θ, h⟩ := c1 i hi; exact ⟨θ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  have c2' : ∀ i, ∃ θ : ℝ, i < n → 0 ≤ θ ∧ θ ≤ 1 ∧ atC 0 Z 0 i 2 = Z .P + ((1 - θ) * atF 0 Z 0 i + θ * atF 0 Z 0 (i + 1)) := fun i => by
    by_cases hi : i < n
    · obtain ⟨θ, h⟩ := c2 i hi; exact ⟨θ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose θ1 hθ1 using c1'
  choose θ2 hθ2 using c2'
  have hxF : ∀ t k, 0 < atF 1 X t k := fun t k => by unfold atF; split_ifs <;> first | exact hX _ | exact one_pos
  have hxC : ∀ t i r, 0 < atC 1 X t i r := fun t i r => by unfold atC; split_ifs <;> first | exact hX _ | exact one_pos
  have e1 : ∑ i ∈ range n, atC 1 X 0 i 1 * atC 0 Z 0 i 1 = ∑ i ∈ range n, atC 1 X 0 i 1 * (Z .K + ((1 - θ1 i) * atF 0 Z 0 i + θ1 i * atF 0 Z 0 (i + 1))) :=
    Finset.sum_congr rfl (fun i hi => by rw [(hθ1 i (mem_range.1 hi)).2.2])
  have e2 : ∑ i ∈ range n, atC 1 X 0 i 2 * atC 0 Z 0 i 2 = ∑ i ∈ range n, atC 1 X 0 i 2 * (Z .P + ((1 - θ2 i) * atF 0 Z 0 i + θ2 i * atF 0 Z 0 (i + 1))) :=
    Finset.sum_congr rfl (fun i hi => by rw [(hθ2 i (mem_range.1 hi)).2.2])
  rw [Finset.sum_add_distrib, e1, e2, ← add_assoc] at l3
  rw [e2] at l2
  have hlP := load n X hX .P 2 (Or.inr rfl) (enzP n) (by
    unfold loading; rw [load_sum]
    have h3 : ∀ c : cset 1 (fun _ => n), X (.C c) = x ⟨.C c, by simp⟩ := fun c => by simp [X]
    have h4 : X .P = x ⟨.P, by simp⟩ := by simp [X]
    simp only [h3, h4]; exact hload)
  obtain ⟨z2, z3⟩ := clamped_kernel n hn (atF 0 Z 0) (Z .K) (Z .P) hstep (atF 1 X 0) (fun i => atC 1 X 0 i 1) (fun i => atC 1 X 0 i 2)
    (fun i => (1 - θ1 i) * atF 0 Z 0 i + θ1 i * atF 0 Z 0 (i + 1)) (fun i => (1 - θ2 i) * atF 0 Z 0 i + θ2 i * atF 0 Z 0 (i + 1)) (X .P)
    (fun k _ => hxF 0 k) (fun i _ => hxC 0 i 1) (fun i _ => hxC 0 i 2) (hX _)
    (fun i hi => ⟨θ1 i, (hθ1 i hi).1, (hθ1 i hi).2.1, rfl⟩) (fun i hi => ⟨θ2 i, (hθ2 i hi).1, (hθ2 i hi).2.1, rfl⟩) hlP l3 l2 ZK
  have hZ : ∀ s, Z s = 0 := by
    intro s
    cases s with
    | K => exact ZK
    | P => exact z2
    | F p =>
      obtain ⟨⟨t, k⟩, hp⟩ := p
      obtain ⟨a, b⟩ := mem_fset.1 hp
      obtain rfl : t = 0 := by omega
      rw [← atF_eq 0 Z]; exact z3 k b
    | C c =>
      obtain ⟨⟨t, i, r⟩, hc⟩ := c
      obtain ⟨a, b, c', d⟩ := mem_cset.1 hc
      obtain rfl : t = 0 := by omega
      rw [← atC_eq 0 Z]
      rcases (show r = 1 ∨ r = 2 by have := d rfl; omega) with rfl | rfl
      · show atC 0 Z 0 i 1 = 0
        rw [(hθ1 i b).2.2, ZK, z3 i b.le, z3 (i + 1) b]; ring
      · show atC 0 Z 0 i 2 = 0
        rw [(hθ2 i b).2.2, z2, z3 i b.le, z3 (i + 1) b]; ring
  intro s
  have := hZ s.1
  simpa [Z, s.2] using this
end EL.NSite

namespace EL.Cascade
open Finset EL.Network
/-- **the unsafe side of Theorem 25 as an instability**: for every λ > 1/W* some state with all loadings ≤ λ has a positive real
eigenvalue -/
theorem S54_unstable (T : ℕ) (n : ℕ → ℕ) (hT : 3 ≤ T) (hn : ∀ u, 1 ≤ n u) (lam : ℝ) (hlam : 1 / Wst T n < lam) :
    ∃ (k : Reaction T n → ℝ) (x : Species T n → ℝ), (net T n).PosSteadyState k x ∧ LoadingLE cascade T n x lam ∧
      ∃ μ : ℝ, 0 < μ ∧ ∃ v : Species T n → ℝ, v ≠ 0 ∧ ((net T n).jac k x).mulVec v = μ • v := by
  obtain ⟨k, x, h1, h2, h3⟩ := EL.Sharp.S54_net T n hT hn lam hlam
  refine ⟨k, x, h1, h2, ?_⟩
  rw [jac_eq] at h3 ⊢
  exact unstable_of_neg (net T n) _ x h3
end EL.Cascade
