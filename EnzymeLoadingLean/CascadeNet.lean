/-
  Phase 44: **the cascade of Theorem 25 / Theorem S151 as a mass-action network.**

  T tiers; tier t has n t sites, hence the forms F(t, 0), …, F(t, n t).  Every enzymatic step is a reversible two-step
  conversion  E + F(t, i) ⇌ C ⇌ E + F(t, i+1).  A complex is a triple (t, i, r): tier t < T, rung i < n t, route r:
    r = 0 : E = F(t-1, n (t-1)), the top form of the tier above (only for t ≥ 1);
    r = 1 : E = K, on every tier;
    r = 2 : E = P, on every tier.
  All steps are reversible with arbitrary positive rates, so the orientation of a step is only a label: P works from
  F(t, i+1) to F(t, i) in the same four reactions.
-/
import EnzymeLoadingLean.SignReduction

set_option Elab.async false

namespace EL.Cascade
open Finset EL.Network

/-- the forms (t, k): t < T, k ≤ n t -/
def fset (T : ℕ) (n : ℕ → ℕ) : Finset (Σ _ : ℕ, ℕ) := (range T).sigma (fun t => range (n t + 1))
/-- the routes of tier t -/
def routes (t : ℕ) : Finset ℕ := if t = 0 then {1, 2} else {0, 1, 2}
/-- the complexes (t, i, r): t < T, i < n t, r a route of tier t -/
def cset (T : ℕ) (n : ℕ → ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) := (range T).sigma (fun t => range (n t) ×ˢ routes t)

theorem mem_fset {T : ℕ} {n : ℕ → ℕ} {t k : ℕ} : (⟨t, k⟩ : Σ _ : ℕ, ℕ) ∈ fset T n ↔ t < T ∧ k ≤ n t := by simp [fset]
theorem mem_cset {T : ℕ} {n : ℕ → ℕ} {t i r : ℕ} : (⟨t, i, r⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ cset T n ↔ t < T ∧ i < n t ∧ r < 3 ∧ (t = 0 → r ≠ 0) := by
  simp only [cset, mem_sigma, mem_range, mem_product, routes]
  by_cases h : t = 0 <;> simp [h] <;> omega

/-- the species -/
inductive Species (T : ℕ) (n : ℕ → ℕ)
  | K
  | P
  | F (p : fset T n)
  | C (c : cset T n)
  deriving DecidableEq

def equivSum (T : ℕ) (n : ℕ → ℕ) : Species T n ≃ (Unit ⊕ Unit) ⊕ (fset T n ⊕ cset T n) where
  toFun | .K => .inl (.inl ()) | .P => .inl (.inr ()) | .F p => .inr (.inl p) | .C c => .inr (.inr c)
  invFun | .inl (.inl ()) => .K | .inl (.inr ()) => .P | .inr (.inl p) => .F p | .inr (.inr c) => .C c
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with (_ | _) | _ | _ <;> rfl
instance (T : ℕ) (n : ℕ → ℕ) : Fintype (Species T n) := Fintype.ofEquiv _ (equivSum T n).symm

section
variable {T : ℕ} {n : ℕ → ℕ}

theorem sum_species (f : Species T n → ℝ) : ∑ s, f s = f .K + f .P + (∑ p, f (.F p) + ∑ c, f (.C c)) := by
  rw [← (equivSum T n).symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [equivSum]

/-- the enzyme of a complex -/
def enz (c : cset T n) : Species T n :=
  if c.1.2.2 = 0 then .F ⟨⟨c.1.1 - 1, n (c.1.1 - 1)⟩, mem_fset.2 ⟨lt_of_le_of_lt (Nat.sub_le _ _) (mem_cset.1 c.2).1, le_rfl⟩⟩
  else if c.1.2.2 = 1 then .K else .P
/-- the two forms of the rung of a complex -/
def lowF (c : cset T n) : Species T n := .F ⟨⟨c.1.1, c.1.2.1⟩, mem_fset.2 ⟨(mem_cset.1 c.2).1, (mem_cset.1 c.2).2.1.le⟩⟩
def highF (c : cset T n) : Species T n := .F ⟨⟨c.1.1, c.1.2.1 + 1⟩, mem_fset.2 ⟨(mem_cset.1 c.2).1, (mem_cset.1 c.2).2.1⟩⟩

/-- the reactions of a complex: 0: E + low → C, 1: C → E + low, 2: C → E + high, 3: E + high → C -/
abbrev Reaction (T : ℕ) (n : ℕ → ℕ) : Type := cset T n × Fin 4
def lhs (r : Reaction T n) : List (Species T n) := ![[enz r.1, lowF r.1], [.C r.1], [.C r.1], [enz r.1, highF r.1]] r.2
def rhs (r : Reaction T n) : List (Species T n) := ![[.C r.1], [enz r.1, lowF r.1], [enz r.1, highF r.1], [.C r.1]] r.2

/-- **the cascade network** -/
def net (T : ℕ) (n : ℕ → ℕ) : RNetwork (Species T n) (Reaction T n) := ⟨fun r s => (lhs r).count s, fun r s => (rhs r).count s⟩

/-- the reverse reaction -/
def rev (r : Reaction T n) : Reaction T n := (r.1, ![1, 0, 3, 2] r.2)
theorem rev_rev (r : Reaction T n) : rev (rev r) = r := by obtain ⟨c, j⟩ := r; fin_cases j <;> rfl
theorem lhs_rev (r : Reaction T n) : (net T n).reactant (rev r) = (net T n).product r := by obtain ⟨c, j⟩ := r; fin_cases j <;> rfl

/-- the enzymes: K, P and the top form of every tier but the last -/
def enzymes (T : ℕ) (n : ℕ → ℕ) : Finset (Species T n) :=
  {.K, .P} ∪ (univ.filter (fun p : fset T n => p.1.2 = n p.1.1 ∧ p.1.1 + 1 < T)).image .F
end

/-- **the cascade model**: loading counts the complexes in which E acts as the enzyme -/
def cascade : CascadeModel where
  σ := Species
  ρ := Reaction
  net := net
  enzymes := enzymes
  cat _ _ E := (univ.filter (fun c => enz c = E)).image .C
  K _ _ := .K
  P _ _ := .P
  K_mem _ _ := by simp [enzymes]
  P_mem _ _ := by simp [enzymes]

/-! ### sums over species, tests -/

section
variable {T : ℕ} {n : ℕ → ℕ}

theorem sum_forms (f : ℕ → ℕ → ℝ) : ∑ p : fset T n, f p.1.1 p.1.2 = ∑ t ∈ range T, ∑ k ∈ range (n t + 1), f t k := by
  rw [Finset.sum_coe_sort (fset T n) (fun p => f p.1 p.2), fset, Finset.sum_sigma]
theorem sum_cpx (f : ℕ → ℕ → ℕ → ℝ) : ∑ c : cset T n, f c.1.1 c.1.2.1 c.1.2.2 =
    ∑ t ∈ range T, ∑ i ∈ range (n t), ((if t = 0 then 0 else f t i 0) + f t i 1 + f t i 2) := by
  rw [Finset.sum_coe_sort (cset T n) (fun c => f c.1 c.2.1 c.2.2), cset, Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold routes; by_cases h : t = 0 <;> simp [h]; ring

theorem sum_count (ψ : Species T n → ℝ) (l : List (Species T n)) : ∑ s, ψ s * (l.count s : ℝ) = (l.map ψ).sum := by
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

theorem test (ψ : Species T n → ℝ) (r : Reaction T n) :
    ∑ s, ψ s * (net T n).stoich s r = ((rhs r).map ψ).sum - ((lhs r).map ψ).sum := by
  rw [← sum_count, ← sum_count, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun s _ => by simp [RNetwork.stoich, net]; ring)

/-- a test function against a combination of reactions -/
theorem test_sum (ψ : Species T n → ℝ) (g : Reaction T n → ℝ) :
    ∑ s, ψ s * ∑ r, (net T n).stoich s r * g r =
      ∑ c : cset T n, ((g (c, 0) - g (c, 1)) * (ψ (.C c) - ψ (enz c) - ψ (lowF c)) + (g (c, 2) - g (c, 3)) * (ψ (enz c) + ψ (highF c) - ψ (.C c))) := by
  have : ∑ s, ψ s * ∑ r, (net T n).stoich s r * g r = ∑ r, g r * ∑ s, ψ s * (net T n).stoich s r := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [this, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp only [Fin.sum_univ_four, test]
  simp [lhs, rhs]; ring
end

/-! ### a rung -/

/-- a route with one-way fluxes f1, b1 (binding of the low form) and f2, b2 (release of the high form) -/
theorem route_step (f1 b1 f2 b2 E z z' C : ℝ) (h1 : 0 < f1) (h2 : 0 < b1) (h3 : 0 < f2) (h4 : 0 < b2) (hs : f1 - b1 - (f2 - b2) = 0)
    (hC : (f1 * (E + z) - b1 * C) - (f2 * C - b2 * (E + z')) = 0) :
    (∃ φ β : ℝ, 0 < φ ∧ 0 < β ∧ f1 - b1 = φ - β ∧ f1 * (E + z) - b1 * C = (φ - β) * E + φ * z - β * z') ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ C = (1 - θ) * z + θ * z' + E := by
  have hd : 0 < b1 + f2 := by linarith
  have e1 : f1 = b1 + f2 - b2 := by linarith
  have eC : C = E + (f1 * z + b2 * z') / (b1 + f2) := by
    field_simp; rw [e1] at hC ⊢; linear_combination -hC
  refine ⟨⟨f1 * f2 / (b1 + f2), b1 * b2 / (b1 + f2), by positivity, by positivity, ?_, ?_⟩, b2 / (b1 + f2), by positivity, ?_, ?_⟩
  · field_simp; rw [e1]; ring
  · rw [eC]; field_simp; rw [e1]; ring
  · rw [div_le_one hd]; linarith
  · rw [eC]; field_simp; rw [e1]; ring

/-- **the width of a rung**: if the enzymes lie in [-α, β] the step is less than α + β -/
theorem rung_lt (φ0 β0 φ1 β1 φ2 β2 E0 E1 E2 z z' α β : ℝ) (h0 : 0 ≤ φ0) (h0' : 0 ≤ β0) (h1 : 0 ≤ φ1) (h1' : 0 ≤ β1) (h2 : 0 < φ2) (h2' : 0 < β2)
    (hs : (φ0 - β0) + (φ1 - β1) + (φ2 - β2) = 0)
    (hz : ((φ0 - β0) * E0 + φ0 * z - β0 * z') + ((φ1 - β1) * E1 + φ1 * z - β1 * z') + ((φ2 - β2) * E2 + φ2 * z - β2 * z') = 0)
    (hS : 0 < α + β) (e0 : -α ≤ E0 ∧ E0 ≤ β) (e1 : -α ≤ E1 ∧ E1 ≤ β) (e2 : -α ≤ E2 ∧ E2 ≤ β) : |z' - z| < α + β := by
  have hD : 0 < φ0 + φ1 + φ2 := by linarith
  have key : ∀ φ b E, 0 ≤ φ → 0 ≤ b → -α ≤ E ∧ E ≤ β → (φ - b) * (E + α) ≤ φ * (α + β) ∧ -(b * (α + β)) ≤ (φ - b) * (E + α) := fun φ b E a1 a2 a3 => by
    constructor <;> nlinarith [mul_nonneg a1 (by linarith [a3.2] : 0 ≤ β - E), mul_nonneg a2 (by linarith [a3.1] : 0 ≤ E + α),
      mul_nonneg a2 (by linarith [a3.2] : 0 ≤ β - E), mul_nonneg a1 (by linarith [a3.1] : 0 ≤ E + α)]
  have k0 := key φ0 β0 E0 h0 h0' e0
  have k1 := key φ1 β1 E1 h1 h1' e1
  have k2 : (φ2 - β2) * (E2 + α) < φ2 * (α + β) ∧ -(β2 * (α + β)) < (φ2 - β2) * (E2 + α) := by
    rcases eq_or_lt_of_le e2.1 with h | h
    · rw [← h]; constructor <;> nlinarith [mul_pos h2 hS, mul_pos h2' hS]
    · constructor <;> nlinarith [mul_nonneg h2.le (by linarith [e2.2] : 0 ≤ β - E2), mul_pos h2' (by linarith : 0 < E2 + α),
        mul_nonneg h2'.le (by linarith [e2.2] : 0 ≤ β - E2), mul_pos h2 (by linarith : 0 < E2 + α)]
  have e : (φ0 + φ1 + φ2) * (z' - z) = (φ0 - β0) * (E0 + α) + (φ1 - β1) * (E1 + α) + (φ2 - β2) * (E2 + α) := by
    have h : φ2 = β0 + β1 + β2 - φ0 - φ1 := by linarith
    subst h; linear_combination -hz
  have hb : β0 + β1 + β2 = φ0 + φ1 + φ2 := by linarith
  rw [abs_lt]; constructor
  · refine lt_of_mul_lt_mul_left (a := φ0 + φ1 + φ2) ?_ hD.le
    have : (φ0 + φ1 + φ2) * -(α + β) = -(β0 * (α + β)) + -(β1 * (α + β)) + -(β2 * (α + β)) := by rw [← hb]; ring
    rw [this, e]; linarith [k0.2, k1.2, k2.2]
  · refine lt_of_mul_lt_mul_left (a := φ0 + φ1 + φ2) ?_ hD.le
    rw [e]; linarith [k0.1, k1.1, k2.1]

end EL.Cascade
