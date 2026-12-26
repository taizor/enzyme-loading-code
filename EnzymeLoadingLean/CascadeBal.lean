/-
  Functions on the species as functions on ℕ, and the linear relations of a tangent flux: the balance of a complex
  (`bal_cpx`), the balance of a rung (`bal_rung`), the conservation laws (`law`), and the loading of an enzyme (`load_le`).
-/
import EnzymeLoadingLean.CascadeNet
import EnzymeLoadingLean.Propagate

set_option Elab.async false

namespace EL.Cascade
open Finset EL.Network EL.Propag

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

end EL.Cascade
