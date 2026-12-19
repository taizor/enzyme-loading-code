/-
  Phase 12 (vertex, step 3–4): closed form of the carried value and concatenation over the segment (τ, t].
  Segment quantities (`seg`): Λ = pr(τ+1..t), E_p = Σ_{τ<s≤t, t−s even} n_s pr(s+1..t), E_q = the same with t − s odd,
  by the recursion (Λ, E_p, E_q) ↦ ((n+1)Λ, n + (n+1) E_q, (n+1) E_p); telescoping Λ = 1 + E_p + E_q (`seg_tel`).
  * `Cst_closed`: C_τ^t(u) = Λ · C_τ^τ(σu) + negPart(u) E_p + posPart(u) E_q, σ = (−1)^{t−τ}.
  * `concat`: Π_t = Λ Π_τ, X_t − Π_t = Λ (X_τ − Π_τ) + [t odd ? E_p : E_q], Z_t = Λ Z_τ + [t odd ? E_q : E_p].
  * `NC_piece`: the non-carrier contribution at tier τ is bounded letterwise by the 8 pieces at tier τ − 1.
-/
import EnzymeLoadingLean.Chain
import EnzymeLoadingLean.ActualC1

namespace EL.Chain
open EL.Support EL.Cones EL.Letters EL.S64 EL.Path Finset

def posPart (u : Row) : ℝ := max u.1 u.2

theorem negPart_neg (u : Row) : negPart (-u) = posPart u := by simp [negPart, posPart]

/-- segment quantities over (τ, s] -/
noncomputable def seg (n : ℕ → ℝ) (τ : ℕ) : ℕ → ℝ × ℝ × ℝ
  | s => if s ≤ τ then (1, 0, 0) else
      let q := seg n τ (s - 1)
      ((n s + 1) * q.1, n s + (n s + 1) * q.2.2, (n s + 1) * q.2.1)
termination_by s => s
decreasing_by omega

theorem seg_self (n : ℕ → ℝ) (τ : ℕ) : seg n τ τ = (1, 0, 0) := by rw [seg]; simp

theorem seg_succ (n : ℕ → ℝ) (τ s : ℕ) (h : τ ≤ s) :
    seg n τ (s + 1) = ((n (s + 1) + 1) * (seg n τ s).1, n (s + 1) + (n (s + 1) + 1) * (seg n τ s).2.2,
      (n (s + 1) + 1) * (seg n τ s).2.1) := by
  rw [seg]; simp [show ¬ (s + 1 ≤ τ) by omega]

theorem seg_tel (n : ℕ → ℝ) (τ : ℕ) : ∀ s, τ ≤ s → (seg n τ s).1 = 1 + (seg n τ s).2.1 + (seg n τ s).2.2
  | s, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [seg_self]; simp
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [seg_succ n τ s' (by omega)]
      have := seg_tel n τ s' (by omega)
      simp only; rw [this]; ring

theorem seg_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (τ : ℕ) : ∀ s, τ ≤ s →
    1 ≤ (seg n τ s).1 ∧ 0 ≤ (seg n τ s).2.1 ∧ 0 ≤ (seg n τ s).2.2
  | s, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [seg_self]; norm_num
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [seg_succ n τ s' (by omega)]
      obtain ⟨h1, h2, h3⟩ := seg_nonneg n hn τ s' (by omega)
      have := hn (s' + 1)
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- the top term: for τ < s, E_p ≥ n_s ≥ 1 -/
theorem seg_top (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (τ s : ℕ) (h : τ ≤ s) : 1 ≤ (seg n τ (s + 1)).2.1 := by
  rw [seg_succ n τ s h]
  obtain ⟨-, -, h3⟩ := seg_nonneg n hn τ s h
  have := hn (s + 1)
  simp only; nlinarith

def flipPow (k : ℕ) (u : Row) : Row := if k % 2 = 0 then u else -u

/-- **closed form of the carried value** -/
theorem Cst_closed (n : ℕ → ℝ) (τ : ℕ) : ∀ t (u : Row), τ ≤ t →
    Cst n τ t u = (seg n τ t).1 * Cst n τ τ (flipPow (t - τ) u) + negPart u * (seg n τ t).2.1 +
      posPart u * (seg n τ t).2.2
  | t, u, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [seg_self]; simp [flipPow]
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [Cst_succ n τ t' (by omega), Cst_closed n τ t' (-u) (by omega), seg_succ n τ t' (by omega)]
      have hf : flipPow (t' - τ) (-u) = flipPow (t' + 1 - τ) u := by
        unfold flipPow
        rw [show t' + 1 - τ = (t' - τ) + 1 by omega]
        split_ifs with h1 h2 h2 <;> first | omega | simp
      rw [hf, negPart_neg, show posPart (-u) = negPart u by simp [negPart, posPart]]
      simp only; ring

/-- **concatenation** of Π, X − Π and Z over the segment -/
theorem concat (n : ℕ → ℝ) (τ : ℕ) : ∀ t, τ ≤ t →
    PiT n t = (seg n τ t).1 * PiT n τ ∧
    XT n t - PiT n t = (seg n τ t).1 * (XT n τ - PiT n τ) + (if Odd t then (seg n τ t).2.1 else (seg n τ t).2.2) ∧
    ZT n t = (seg n τ t).1 * ZT n τ + (if Odd t then (seg n τ t).2.2 else (seg n τ t).2.1)
  | t, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [seg_self]; simp
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      obtain ⟨h1, h2, h3⟩ := concat n τ t' (by omega)
      rw [seg_succ n τ t' (by omega), XT_succ, ZT_succ, PiT_succ]
      have hX : XT n t' = PiT n t' + ((seg n τ t').1 * (XT n τ - PiT n τ) +
          (if Odd t' then (seg n τ t').2.1 else (seg n τ t').2.2)) := by linarith
      rw [hX, h3, h1]
      rcases Nat.even_or_odd t' with he | ho
      · have h1' : Odd (t' + 1) := he.add_one
        have h2' : ¬ Odd t' := Nat.not_odd_iff_even.2 he
        have h3' : ¬ Even (t' + 1) := Nat.not_even_iff_odd.2 h1'
        simp only [h1', h2', h3', if_true, if_false]
        refine ⟨by ring, by ring, by ring⟩
      · have h1' : ¬ Odd (t' + 1) := Nat.not_odd_iff_even.2 ho.add_one
        have h3' : Even (t' + 1) := ho.add_one
        simp only [h1', ho, h3', if_true, if_false]
        refine ⟨by ring, by ring, by ring⟩

end EL.Chain
