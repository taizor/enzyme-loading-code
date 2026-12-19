/-
  Phase 15 (Prop S59, H1 for every T ≥ 4): every form of the path without its last tier, or without its first
  tier, lies below a form of the path, hence W* of the sub-path is at most W* of the path.

  Comparisons (L = index of the last tier of the path):
    (A) drop last, rule form i ≤ L - 2  →  rule form i;
    (B) drop first, rule form i  →  rule form i + 1;
    (C) drop last, last form (odd T') or main last form (even T')  →  rule form L - 1;
    (D) drop first, last form or main last form  →  main last form (even T) or last form (odd T);
    (E) odd T, the additional form of the sub-path (either end)  →  last form.
  (A), (B): in the variables of the forms with the common sums cancelled; (C)-(E): EL.H1 closed forms and H1Poly.
-/
import EnzymeLoadingLean.H1Forms
import EnzymeLoadingLean.H1Poly

namespace EL.H1
open Finset EL.Path

/-! ## Polynomial cores of (A) and (B) -/

theorem P_A (k c d M N n S t : ℝ) (hk : 1 ≤ k) (hc : 1 ≤ c) (hd : 0 ≤ d) (hM : 1 ≤ M) (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hS : 0 ≤ S) (ht : 0 ≤ t)
    (h1 : (2 * k * (c + d) + 1) * M - 1 ≤ k * (c * M * (N + 2) + 2 * d * (M * (N + 1))) + S)
    (h3 : (2 * k * (c + d) + 1) * (M * (N + 1)) - 1 ≤
      k * (c * (M * (N + 1)) * (n + 2) + 2 * d * (M * (N + 1) * (n + 1))) + (S + t)) :
    Wstar (k * (c * M * (N + 2) + 2 * d * (M * (N + 1))) + S) ((2 * k * (c + d) + 1) * M - 1) ≤
      Wstar (k * (c * (M * (N + 1)) * (n + 2) + 2 * d * (M * (N + 1) * (n + 1))) + (S + t))
        ((2 * k * (c + d) + 1) * (M * (N + 1)) - 1) := by
  refine Wstar_le_of _ _ _ _ h1 ?_ h3 ?_ ?_
  all_goals
    shift1 k; shift1 c; shift1 M; shift1 N; shift1 n
    lift d to NNReal using hd; lift S to NNReal using hS; lift t to NNReal using ht
    nnpoly

theorem P_B (k e q M u n S : ℝ) (hk : 1 ≤ k) (he : 1 ≤ e) (hq : 0 ≤ q) (hM : 1 ≤ M) (hu : 1 ≤ u) (hn : 1 ≤ n)
    (hS : 0 ≤ S)
    (h1 : (2 * k * (e + q) + 1) * M - 1 ≤ k * (e * M * (n + 2) + 2 * q * (M * (n + 1))) + S)
    (h3 : (2 * k * ((u + 1) * (e + q)) + 1) * M - 1 ≤
      k * ((u * (e + q) + q) * M * (n + 2) + 2 * e * (M * (n + 1))) + S) :
    Wstar (k * (e * M * (n + 2) + 2 * q * (M * (n + 1))) + S) ((2 * k * (e + q) + 1) * M - 1) ≤
      Wstar (k * ((u * (e + q) + q) * M * (n + 2) + 2 * e * (M * (n + 1))) + S)
        ((2 * k * ((u + 1) * (e + q)) + 1) * M - 1) := by
  refine Wstar_le_of _ _ _ _ h1 ?_ h3 ?_ ?_
  all_goals
    shift1 k; shift1 e; shift1 M; shift1 u; shift1 n
    lift q to NNReal using hq; lift S to NNReal using hS
    nnpoly

/-! ## (A): drop last, rule forms -/

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u)
include hn

theorem prI_le_succ (a b : ℕ) (h : a ≤ b) : prI n a b ≤ prI n a (b + 1) := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  rw [prI_succ n a b h]
  have := prI_pos n h0 a b
  nlinarith [h0 b]

theorem rule_sum_nonneg (L i : ℕ) :
    0 ≤ ∑ j ∈ Ico (i + 1) L, n j * (if j % 2 = (L - 1) % 2 then P n L (j + 1) else M n L j) := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  refine Finset.sum_nonneg (fun j _ => mul_nonneg (h0 j) ?_)
  split_ifs
  · exact le_of_lt (prI_pos n h0 _ _)
  · exact le_of_lt (prI_pos n h0 _ _)

theorem rule_sum_mono (L i : ℕ) (hi : i < L) :
    ∑ j ∈ Ico (i + 1) L, n j * (if j % 2 = (L - 1) % 2 then P n L (j + 1) else M n L j) ≤
      ∑ j ∈ Ico (i + 1) (L + 1), n j * (if j % 2 = (L + 1 - 1) % 2 then P n (L + 1) (j + 1) else M n (L + 1) j) := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  rw [Finset.sum_Ico_succ_top (by omega : i + 1 ≤ L)]
  have hlast : 0 ≤ n L * (if L % 2 = (L + 1 - 1) % 2 then P n (L + 1) (L + 1) else M n (L + 1) L) := by
    refine mul_nonneg (h0 L) ?_
    split_ifs
    · exact le_of_lt (prI_pos n h0 _ _)
    · exact le_of_lt (prI_pos n h0 _ _)
  have hterm : ∀ j ∈ Ico (i + 1) L,
      n j * (if j % 2 = (L - 1) % 2 then P n L (j + 1) else M n L j) ≤
        n j * (if j % 2 = (L + 1 - 1) % 2 then P n (L + 1) (j + 1) else M n (L + 1) j) := by
    intro j hj
    have hjL : j < L := by simp at hj; omega
    refine mul_le_mul_of_nonneg_left ?_ (h0 j)
    by_cases h : j % 2 = L % 2
    · rw [if_neg (by omega), if_pos (by omega)]
      unfold M P
      exact le_trans (prI_le_succ n hn _ _ (by omega)) (prI_le_succ n hn _ _ (by omega))
    · rw [if_pos (by omega), if_neg (by omega)]
      unfold M P; rfl
  linarith [Finset.sum_le_sum hterm]

/-- **(A)** -/
theorem cmpA (L i : ℕ) (hi : i < L) :
    Wstar (beta n L i) (delta n L i) ≤ Wstar (beta n (L + 1) i) (delta n (L + 1) i) := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  set S := ∑ j ∈ Ico (i + 1) L, n j * (if j % 2 = (L - 1) % 2 then P n L (j + 1) else M n L j) with hSdef
  set S' := ∑ j ∈ Ico (i + 1) (L + 1),
    n j * (if j % 2 = (L + 1 - 1) % 2 then P n (L + 1) (j + 1) else M n (L + 1) j) with hS'def
  have hS := rule_sum_nonneg n hn L i
  have hSS := rule_sum_mono n hn L i hi
  have hM1 : M n (L + 1) i = M n L i * (n L + 1) := by unfold M; exact prI_succ n (i + 1) L (by omega)
  have hP0 : P n L (i + 1) = M n L i * (n L + 1) := P_eq n L (i + 1) (by omega)
  have hP1 : P n (L + 1) (i + 1) = M n L i * (n L + 1) * (n (L + 1) + 1) := by
    rw [P_eq n (L + 1) (i + 1) (by omega), ← hM1]; rfl
  have hb : beta n L i = n i * (c n i * M n L i * (n L + 2) + 2 * d n i * (M n L i * (n L + 1))) + S := by
    unfold beta; rw [hP0]
  have hb' : beta n (L + 1) i = n i * (c n i * (M n L i * (n L + 1)) * (n (L + 1) + 2) +
      2 * d n i * (M n L i * (n L + 1) * (n (L + 1) + 1))) + (S + (S' - S)) := by
    unfold beta; rw [hP1, hM1]; ring
  have hd : delta n L i = (2 * n i * (c n i + d n i) + 1) * M n L i - 1 := by unfold delta; rw [Pi_cd]
  have hd' : delta n (L + 1) i = (2 * n i * (c n i + d n i) + 1) * (M n L i * (n L + 1)) - 1 := by
    unfold delta; rw [Pi_cd, hM1]
  have h1 := delta_le_beta n L hn i hi
  have h3 := delta_le_beta n (L + 1) hn i (by omega)
  rw [hb, hd] at h1 ⊢; rw [hb', hd'] at h3 ⊢
  exact P_A _ _ _ _ _ _ _ _ (hn i) (cd_bounds n hn i).1 (d_nonneg n hn i) (prI_ge_one n h0 _ _) (hn L)
    (hn (L + 1)) hS (by linarith) h1 h3

/-! ## (B): drop first, rule forms -/

omit hn in
theorem M_sh (L i : ℕ) : M (sh n) L i = M n (L + 1) (i + 1) := by unfold M; rw [prI_sh]
omit hn in
theorem P_sh (L k : ℕ) : P (sh n) L k = P n (L + 1) (k + 1) := by unfold P; rw [prI_sh]

omit hn in
theorem rule_sum_sh (L i : ℕ) (hi : i < L) :
    ∑ j ∈ Ico (i + 1) L, sh n j * (if j % 2 = (L - 1) % 2 then P (sh n) L (j + 1) else M (sh n) L j) =
      ∑ j ∈ Ico (i + 1 + 1) (L + 1),
        n j * (if j % 2 = (L + 1 - 1) % 2 then P n (L + 1) (j + 1) else M n (L + 1) j) := by
  rw [← Finset.sum_Ico_add' (fun j => n j * (if j % 2 = (L + 1 - 1) % 2 then P n (L + 1) (j + 1)
    else M n (L + 1) j)) (i + 1) L 1]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjL : j < L := by simp at hj; omega
  rw [sh_apply, P_sh, M_sh]
  by_cases h : j % 2 = (L - 1) % 2
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

/-- **(B)** -/
theorem cmpB (L i : ℕ) (hi : i < L) :
    Wstar (beta (sh n) L i) (delta (sh n) L i) ≤ Wstar (beta n (L + 1) (i + 1)) (delta n (L + 1) (i + 1)) := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hn' : ∀ u, 1 ≤ sh n u := fun u => hn (u + 1)
  set S := ∑ j ∈ Ico (i + 1 + 1) (L + 1),
    n j * (if j % 2 = (L + 1 - 1) % 2 then P n (L + 1) (j + 1) else M n (L + 1) j) with hSdef
  have hS : 0 ≤ S := rule_sum_nonneg n hn (L + 1) (i + 1)
  set Mm := M n (L + 1) (i + 1) with hMm
  have hP : P n (L + 1) (i + 1 + 1) = Mm * (n (L + 1) + 1) := P_eq n (L + 1) (i + 1 + 1) (by omega)
  -- the c, d of the shifted path in terms of e = d_{i+1}(n) and q = d_i(sh n)
  set e := d n (i + 1) with he
  set q := d (sh n) i with hq
  have hc' : c (sh n) i = e := (d_sh n i).symm
  have hPi' : Pi (sh n) i = e + q := by rw [Pi_cd, hc']
  have hc : c n (i + 1) = n 0 * (e + q) + q := by rw [c_sh, hPi']
  have hPi : Pi n (i + 1) = (n 0 + 1) * (e + q) := by rw [Pi_sh, hPi']
  have hb : beta (sh n) L i = n (i + 1) * (e * Mm * (n (L + 1) + 2) + 2 * q * (Mm * (n (L + 1) + 1))) + S := by
    unfold beta; rw [rule_sum_sh n L i hi, M_sh, P_sh, hP, hc']; simp only [sh_apply]; rfl
  have hb' : beta n (L + 1) (i + 1) =
      n (i + 1) * ((n 0 * (e + q) + q) * Mm * (n (L + 1) + 2) + 2 * e * (Mm * (n (L + 1) + 1))) + S := by
    unfold beta; rw [hP, hc]
  have hd : delta (sh n) L i = (2 * n (i + 1) * (e + q) + 1) * Mm - 1 := by
    unfold delta; rw [hPi', M_sh]; simp only [sh_apply]; rfl
  have hd' : delta n (L + 1) (i + 1) = (2 * n (i + 1) * ((n 0 + 1) * (e + q)) + 1) * Mm - 1 := by
    unfold delta; rw [hPi]
  have h1 := delta_le_beta (sh n) L hn' i hi
  have h3 := delta_le_beta n (L + 1) hn (i + 1) (by omega)
  rw [hb, hd] at h1 ⊢; rw [hb', hd'] at h3 ⊢
  have he1 : 1 ≤ e := by
    rcases (cd_bounds n hn (i + 1)).2 with h | h
    · omega
    · exact h
  exact P_B _ _ _ _ _ _ _ (hn (i + 1)) he1 (d_nonneg (sh n) hn' i) (prI_ge_one n h0 _ _) (hn 0) (hn (L + 1))
    hS h1 h3

end

end EL.H1
