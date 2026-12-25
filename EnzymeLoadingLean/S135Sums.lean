/-
  Phase 42: closed words that rise at 1 ≤ j ≤ L - 3 (Propositions S99 to S135), the size bounds, part 1.

  Exact forms of the quantities at a cut:
    X_τ = (n_τ + 1)(c_τ + 2 d_τ) - (1 - ε_τ),  Z_τ + 1 = (n_τ + 1) c_τ + (1 - ε_τ),      ε_τ = [τ even],
    X_j = X_τ p + O,  Z_j = Z_τ p + E,   p = Π_{τ < u ≤ j} (n_u + 1),  O + E = p - 1,
    β_τ = (n_L + 1) Am τ (L-1) + Bp τ (L-1),
  and the bounds W + 1 ≥ β_τ, W + 1 ≥ n_L (X_{L-1} + ε_{L-1}) + Z_{L-2}.
-/
import EnzymeLoadingLean.S139Special

namespace EL.S135
open Finset EL EL.Path EL.S92 EL.S139

section
variable (n : ℕ → ℝ)

theorem WSI_split (f : ℕ → ℝ) (a k b : ℕ) (h1 : a ≤ k) (h2 : k ≤ b) :
    WSI n f a b = WSI n f a k * prI n k b + WSI n f k b := by
  induction b, h2 using Nat.le_induction with
  | base => rw [prI_self, WSI_empty]; ring
  | succ b hb ih => rw [WSI_succ n f a b (by omega), WSI_succ n f k b hb, prI_succ n k b hb, ih]; ring

theorem same_oth (t a b : ℕ) (h : a ≤ b) : WSI n (sameW n t) a b + WSI n (othW n t) a b = prI n a b - 1 := by
  rw [← WSI_add, prI_telescope n a b h]
  have : (fun j => sameW n t j + othW n t j) = n := by
    funext j; rw [sameW_eq, othW_eq]; split_ifs <;> ring
  rw [this]; ring

theorem odd_even (a b : ℕ) (h : a ≤ b) : WSI n (oddW n) a b + WSI n (evenW n) a b = prI n a b - 1 := by
  rw [← WSI_add, prI_telescope n a b h]
  have : (fun j => oddW n j + evenW n j) = n := by
    funext j; unfold oddW evenW
    rcases Nat.even_or_odd j with h | h
    · simp [h, Nat.not_odd_iff_even.2 h]
    · simp [h, Nat.not_even_iff_odd.2 h]
  rw [this]; ring

theorem XT_split (τ j : ℕ) (h : τ ≤ j) :
    XT n j = XT n τ * prI n (τ + 1) (j + 1) + WSI n (oddW n) (τ + 1) (j + 1) := by
  unfold XT PiT; rw [WSI_split n _ 0 (τ + 1) (j + 1) (by omega) (by omega), prI_split' n 0 (τ + 1) (j + 1) (by omega) (by omega)]
  ring

theorem ZT_split (τ j : ℕ) (h : τ ≤ j) :
    ZT n j = ZT n τ * prI n (τ + 1) (j + 1) + WSI n (evenW n) (τ + 1) (j + 1) := by
  unfold ZT; rw [WSI_split n _ 0 (τ + 1) (j + 1) (by omega) (by omega)]

/-- X_τ and Z_τ in c_τ, d_τ -/
theorem XT_cd (τ : ℕ) : XT n τ = (n τ + 1) * (c n τ + 2 * d n τ) - (1 - eps τ) := by
  rcases τ with _ | t
  · obtain ⟨-, hX, -⟩ := XZ_init n; rw [hX]; simp [c, d, Pi, prI_self, eps]
  · have h := sc_stop n t
    unfold sc at h
    rcases Nat.even_or_odd t with he | ho
    · have h1 : Odd (t + 1) := he.add_one
      rw [if_pos he] at h
      have e : c n (t + 1) + 2 * d n (t + 1) = XT n t + 1 := by
        unfold c XT PiT Pi; rw [d_succ_eq, if_pos he]; ring
      rw [XT_succ, if_pos h1, e]; simp only [eps, if_neg (Nat.not_even_iff_odd.2 h1)]; ring
    · have h1 : Even (t + 1) := ho.add_one
      have h2 : ¬ Even t := Nat.not_even_iff_odd.2 ho
      have e : c n (t + 1) + 2 * d n (t + 1) = XT n t := by
        unfold c XT PiT Pi; rw [d_succ_eq, if_neg h2]; ring
      rw [XT_succ, if_neg (Nat.not_odd_iff_even.2 h1), e]; simp only [eps, if_pos h1]; ring

theorem ZT_cd (τ : ℕ) : ZT n τ + 1 = (n τ + 1) * c n τ + (1 - eps τ) := by
  have h1 := XZ_sum n τ
  have h2 := XT_cd n τ
  have h3 : PiT n τ = (n τ + 1) * (c n τ + d n τ) := by
    unfold PiT; rw [prI_succ n 0 τ (by omega)]; unfold c Pi; ring
  rw [h3] at h1; linarith

/-- c at the next tier -/
theorem c_next (τ : ℕ) : c n (τ + 1) = ZT n τ + (1 - eps τ) := by
  have h := ZT_cd n τ
  rw [c_succ]; unfold eps at *
  rcases Nat.even_or_odd τ with he | ho
  · rw [if_pos he] at *; rw [Even.neg_one_pow he]; linarith
  · have h2 : ¬ Even τ := Nat.not_even_iff_odd.2 ho
    rw [if_neg h2] at *; rw [Odd.neg_one_pow ho]; linarith

/-- the rule form at tier i -/
theorem beta_AB (l i : ℕ) (hi : i ≤ l) : beta n (l + 1) i = (n (l + 1) + 1) * Am n i l + Bp n i l := by
  have hP : ∀ j, j ≤ l + 1 → P n (l + 1) j = prI n j (l + 1) * (n (l + 1) + 1) := fun j hj => P_eq n (l + 1) j hj
  unfold beta Am Bp sc
  have hs : ∑ j ∈ Ico (i + 1) (l + 1), n j * (if j % 2 = (l + 1 - 1) % 2 then P n (l + 1) (j + 1) else M n (l + 1) j) =
      (n (l + 1) + 1) * WSI n (sameW n l) (i + 1) (l + 1) + WSI n (othW n l) (i + 1) (l + 1) := by
    unfold WSI; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j + 1 ≤ l + 1 := by have := (Finset.mem_Ico.1 hj).2; omega
    rw [sameW_eq, othW_eq, show l + 1 - 1 = l from rfl]
    split_ifs
    · rw [hP _ hj']; ring
    · unfold M; ring
  rw [hs, hP (i + 1) (by omega)]; unfold M; ring

end

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u)
include hn

theorem w0 (f : ℕ → ℝ) (hf : f = sameW n 0 ∨ f = sameW n 1) (a b : ℕ) : 0 ≤ WSI n f a b := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  apply WSI_nonneg n h0; intro j
  rcases hf with rfl | rfl <;> (rw [sameW_eq]; split_ifs <;> simp [h0 j])

/-- same and oth are the odd and the even weights, in the order of the parity of t -/
theorem so_cases (t : ℕ) : (sameW n t = evenW n ∧ othW n t = oddW n ∧ Even t) ∨
    (sameW n t = oddW n ∧ othW n t = evenW n ∧ Odd t) := by
  unfold sameW othW
  rcases Nat.even_or_odd t with h | h
  · left; simp [h]
  · right; simp [h, Nat.not_even_iff_odd.2 h]

theorem even0 (a b : ℕ) : 0 ≤ WSI n (evenW n) a b :=
  WSI_nonneg n (fun u => by linarith [hn u]) _ (fun j => by unfold evenW; split_ifs <;> linarith [hn j]) _ _
theorem odd0 (a b : ℕ) : 0 ≤ WSI n (oddW n) a b :=
  WSI_nonneg n (fun u => by linarith [hn u]) _ (fun j => by unfold oddW; split_ifs <;> linarith [hn j]) _ _

theorem XT_mono (j t : ℕ) (h : j ≤ t) : XT n j * prI n (j + 1) (t + 1) ≤ XT n t := by
  rw [XT_split n j t h]; linarith [odd0 n hn (j + 1) (t + 1)]
theorem ZT_mono (j t : ℕ) (h : j ≤ t) : ZT n j * prI n (j + 1) (t + 1) ≤ ZT n t := by
  rw [ZT_split n j t h]; linarith [even0 n hn (j + 1) (t + 1)]

/-- **the main last forms**: W + 1 ≥ n_L (X_{L-1} + ε_{L-1}) + Z_{L-2}, with Z_{L-1} for odd T -/
theorem F_bound (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    n (m + 3) * (XT n (m + 2) + eps (m + 2)) + ZT n (m + 1) ≤ W + 1 ∧
      (Odd m → n (m + 3) * (XT n (m + 2) + eps (m + 2)) + ZT n (m + 2) ≤ W + 1) := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hZ := (XZ_bounds n hn (m + 1)).2.2.1
  have eX : XT n m = (n 0 + 1) * Pim n m + S0r n m := by
    have h := XT_split n 0 m (by omega)
    obtain ⟨-, hX, -⟩ := XZ_init n
    rw [hX] at h; exact h
  have eZ : ZT n m = n 0 * Pim n m + S1r n m := by
    have h := ZT_split n 0 m (by omega)
    obtain ⟨-, -, hX⟩ := XZ_init n
    rw [hX] at h; exact h
  rcases Nat.even_or_odd m with he | ho
  · refine ⟨?_, fun ho => absurd he (Nat.not_even_iff_odd.2 ho)⟩
    have h1 : Odd (m + 1) := he.add_one
    have h2 : Even (m + 2) := h1.add_one
    have hW' : WstarEven n (m + 3) ≤ W := by
      unfold WstarT at hW; rw [if_neg (by rw [Nat.not_odd_iff_even]; exact h2.add (by decide : Even 2))] at hW; exact hW
    have := (wstar_bounds_even n m hn he W hW').2.1
    rw [betaMain_eq m he] at this
    rw [XT_succ, XT_succ, ZT_succ, if_pos h1, if_neg (Nat.not_odd_iff_even.2 h2), if_neg (Nat.not_even_iff_odd.2 h1), eX, eZ]
    simp only [eps, if_pos h2]
    linarith
  · have h1 : Even (m + 1) := ho.add_one
    have h2 : Odd (m + 2) := h1.add_one
    have hW' : WstarOdd n (m + 3) ≤ W := by
      unfold WstarT at hW; rw [if_pos (h2.add_even (by decide : Even 2))] at hW; exact hW
    have h := (wstar_bounds n m hn W hW').2.1
    rw [betaLast_eq m ho] at h
    have hz : ZT n (m + 1) ≤ ZT n (m + 2) := by
      rw [ZT_succ n (m + 1), if_neg (Nat.not_even_iff_odd.2 h2)]; nlinarith [hn (m + 2)]
    suffices hh : n (m + 3) * (XT n (m + 2) + eps (m + 2)) + ZT n (m + 2) ≤ W + 1 from ⟨by linarith, fun _ => hh⟩
    refine le_trans (le_of_eq ?_) h
    rw [XT_succ, XT_succ, ZT_succ, ZT_succ, if_pos h2, if_neg (Nat.not_odd_iff_even.2 h1),
      if_neg (Nat.not_even_iff_odd.2 h2), if_pos h1, eX, eZ]
    simp only [eps, if_neg (Nat.not_even_iff_odd.2 h2)]
    rw [Pim_eq n m]; ring

end

end EL.S135
