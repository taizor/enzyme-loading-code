/-
  Phase 15: **Proposition S59** (sub-path monotonicity, (H1) of Prop S58) for every T ≥ 4:
    W*(path without its last tier) ≤ W*(path),  W*(path without its first tier) ≤ W*(path),
  for real sizes n_t ≥ 1, with W* = EL.Path.WstarT (the largest root over all forms).
  Comparisons (C), (D), (E) of the last forms are assembled here from the closed forms (H1Forms) and the
  polynomial cores (H1Poly); (A), (B) are in H1Comp.
-/
import EnzymeLoadingLean.H1Comp

namespace EL.H1
open Finset EL.Path

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ)
include hn

/-- (C), even T = 2m + 4 -/
theorem cmpC_even : Wstar (betaLast n (2 * m + 2)) (deltaLast n (2 * m + 2)) ≤
    Wstar (beta n (2 * m + 2 + 1) (2 * m + 2)) (delta n (2 * m + 2 + 1) (2 * m + 2)) := by
  rw [betaLast_cd, deltaLast_cd, beta_last_tier, delta_last_tier]
  exact P_Ceven _ _ _ _ (cd_bounds n hn _).1 (d_nonneg n hn _) (hn _) (hn _)

/-- (C), odd T = 2m + 5 -/
theorem cmpC_odd : Wstar (betaMain n (2 * m + 3)) (deltaMain n (2 * m + 3)) ≤
    Wstar (beta n (2 * m + 3 + 1) (2 * m + 3)) (delta n (2 * m + 3 + 1) (2 * m + 3)) := by
  have hc : c n (2 * m + 3) = (n (2 * m + 2) + 1) * c n (2 * m + 2) - 1 := by
    have := c_ev n (m + 1); rwa [show 2 * (m + 1) = 2 * m + 2 by ring] at this
  have hd : d n (2 * m + 3) = (n (2 * m + 2) + 1) * d n (2 * m + 2) + 1 := by
    have := d_ev n (m + 1); rwa [show 2 * (m + 1) = 2 * m + 2 by ring] at this
  rw [betaMain_cd, deltaMain_cd, beta_last_tier, delta_last_tier, hc, hd]
  exact P_Codd _ _ _ _ _ (cd_bounds n hn _).1 (d_nonneg n hn _) (hn _) (hn _) (hn _)

/-- (E), odd T = 2m + 5, drop last -/
theorem cmpE_last : Wstar (betaExtra n (2 * m + 3)) (deltaExtra n (2 * m + 3)) ≤
    Wstar (betaLast n (2 * (m + 1) + 2)) (deltaLast n (2 * (m + 1) + 2)) := by
  have hn2 : ∀ u, 1 ≤ sh (sh n) u := fun u => hn (u + 1 + 1)
  have hc := c_sh2 n (2 * m + 2)
  have hd := d_sh2 n (2 * m + 2)
  have hc2 := c_od (sh (sh n)) m
  have hd2 := d_od (sh (sh n)) m
  rw [Pi_cd] at hc hd
  simp only [sh_apply] at hc2 hd2
  rw [betaExtra_cd, deltaExtra_cd, betaLast_cd, deltaLast_cd, show 2 * (m + 1) + 2 = 2 * m + 2 + 2 by ring, hc, hd,
    hc2, hd2]
  exact P_Elast _ _ _ _ _ _ (hn 0) (hn 1) (cd_bounds _ hn2 _).1 (d_nonneg _ hn2 _) (hn _) (hn _)

/-- (D), even T = 2m + 4, drop first -/
theorem cmpD_even : Wstar (betaLast (sh n) (2 * m + 2)) (deltaLast (sh n) (2 * m + 2)) ≤
    Wstar (betaMain n (2 * m + 3)) (deltaMain n (2 * m + 3)) := by
  have hn2 : ∀ u, 1 ≤ sh (sh n) u := fun u => hn (u + 1 + 1)
  have h1 := c_od (sh n) m
  have h2 := d_od (sh n) m
  have h3 := c_sh (sh n) (2 * m)
  have h4 := d_sh (sh n) (2 * m)
  have h5 := c_sh n (2 * m + 1)
  have h6 := d_sh n (2 * m + 1)
  rw [Pi_cd] at h3 h5
  rw [h4] at h5
  simp only [sh_apply] at h1 h2 h3
  rw [betaLast_cd, deltaLast_cd, betaMain_cd, deltaMain_cd, h5, h6, h1, h2, h3, h4]
  simp only [sh_apply]
  exact P_Deven _ _ _ _ _ _ (hn 0) (hn 1) (cd_bounds _ hn2 _).1 (d_nonneg _ hn2 _) (hn _) (hn _)

/-- (D), odd T = 2m + 5, drop first -/
theorem cmpD_odd : Wstar (betaMain (sh n) (2 * m + 3)) (deltaMain (sh n) (2 * m + 3)) ≤
    Wstar (betaLast n (2 * (m + 1) + 2)) (deltaLast n (2 * (m + 1) + 2)) := by
  have hn1 : ∀ u, 1 ≤ sh n u := fun u => hn (u + 1)
  have h1 := c_sh n (2 * m + 3)
  have h2 := d_sh n (2 * m + 3)
  have h3 : c (sh n) (2 * m + 3) = (n (2 * m + 3) + 1) * c (sh n) (2 * m + 2) - 1 := by
    have := c_ev (sh n) (m + 1); simp only [sh_apply] at this
    rwa [show 2 * (m + 1) = 2 * m + 2 by ring] at this
  have h4 : d (sh n) (2 * m + 3) = (n (2 * m + 3) + 1) * d (sh n) (2 * m + 2) + 1 := by
    have := d_ev (sh n) (m + 1); simp only [sh_apply] at this
    rwa [show 2 * (m + 1) = 2 * m + 2 by ring] at this
  rw [Pi_cd] at h1
  rw [betaMain_cd, deltaMain_cd, betaLast_cd, deltaLast_cd, show 2 * (m + 1) + 2 = 2 * m + 3 + 1 by ring, h1, h2,
    h3, h4]
  simp only [sh_apply]
  exact P_Dodd _ _ _ _ _ (hn 0) (cd_bounds _ hn1 _).1 (d_nonneg _ hn1 _) (hn _) (hn _)

/-- (E), odd T = 2m + 5, drop first -/
theorem cmpE_first : Wstar (betaExtra (sh n) (2 * m + 3)) (deltaExtra (sh n) (2 * m + 3)) ≤
    Wstar (betaLast n (2 * (m + 1) + 2)) (deltaLast n (2 * (m + 1) + 2)) := by
  have hn3 : ∀ u, 1 ≤ sh (sh (sh n)) u := fun u => hn (u + 1 + 1 + 1)
  have h1 := c_sh n (2 * m + 3)
  have h2 := d_sh n (2 * m + 3)
  have h3 := c_sh (sh n) (2 * m + 2)
  have h4 := d_sh (sh n) (2 * m + 2)
  have h5 := c_sh (sh (sh n)) (2 * m + 1)
  have h6 := d_sh (sh (sh n)) (2 * m + 1)
  rw [Pi_cd] at h1 h3 h5
  rw [h4, h3, h5, h6] at h1
  rw [h3, h5, h6] at h2
  simp only [sh_apply] at h1 h2
  rw [betaExtra_cd, deltaExtra_cd, betaLast_cd, deltaLast_cd, show 2 * (m + 1) + 2 = 2 * m + 3 + 1 by ring, h1, h2]
  simp only [sh_apply]
  exact P_Efirst _ _ _ _ _ _ (hn 0) (hn 1) (hn 2) (cd_bounds _ hn3 _).1 (d_nonneg _ hn3 _) (hn _)

end

/-! ## Assembly over all forms -/

theorem WstarL_le (f0 : ℝ × ℝ) (fs : List (ℝ × ℝ)) (X : ℝ) (h : ∀ f ∈ f0 :: fs, Wstar f.1 f.2 ≤ X) :
    WstarL f0 fs ≤ X := by
  induction fs with
  | nil => simpa [WstarL] using h f0 List.mem_cons_self
  | cons g gs ih =>
    simp only [WstarL, List.foldr_cons] at ih ⊢
    refine max_le (h g (List.mem_cons_of_mem _ List.mem_cons_self)) (ih (fun f hf => h f ?_))
    rcases List.mem_cons.1 hf with rfl | hf
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)

section
variable (n : ℕ → ℝ)

theorem le_WstarOdd_last (L : ℕ) : Wstar (betaLast n L) (deltaLast n L) ≤ WstarOdd n L := by
  unfold WstarOdd; exact le_WstarL (betaLast n L, deltaLast n L) _ (betaLast n L, deltaLast n L) List.mem_cons_self

theorem le_WstarOdd_rule (L j : ℕ) (hj : j < L) : Wstar (beta n L j) (delta n L j) ≤ WstarOdd n L :=
  le_WstarL _ _ (beta n L j, delta n L j)
    (List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, Finset.mem_toList.2 (Finset.mem_range.2 hj), rfl⟩))

theorem le_WstarEven_main (L : ℕ) : Wstar (betaMain n L) (deltaMain n L) ≤ WstarEven n L := by
  unfold WstarEven; exact le_WstarL (betaMain n L, deltaMain n L) _ (betaMain n L, deltaMain n L) List.mem_cons_self

theorem le_WstarEven_extra (L : ℕ) : Wstar (betaExtra n L) (deltaExtra n L) ≤ WstarEven n L :=
  le_WstarL _ _ (betaExtra n L, deltaExtra n L) (List.mem_cons_of_mem _ List.mem_cons_self)

theorem le_WstarEven_rule (L j : ℕ) (hj : j < L) : Wstar (beta n L j) (delta n L j) ≤ WstarEven n L :=
  le_WstarL _ _ (beta n L j, delta n L j) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map.2 ⟨j, Finset.mem_toList.2 (Finset.mem_range.2 hj), rfl⟩)))

theorem mem_rules {L : ℕ} {f : ℝ × ℝ} (hf : f ∈ (range L).toList.map (fun i => (beta n L i, delta n L i))) :
    ∃ i < L, f = (beta n L i, delta n L i) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
  exact ⟨i, Finset.mem_range.1 (Finset.mem_toList.1 hi), rfl⟩

variable (hn : ∀ u, 1 ≤ n u)
include hn

/-- drop the last tier, even T = 2m + 4 -/
theorem drop_last_even (m : ℕ) : WstarOdd n (2 * m + 2) ≤ WstarEven n (2 * m + 2 + 1) := by
  apply WstarL_le; intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · exact le_trans (cmpC_even n hn m) (le_WstarEven_rule n _ _ (by omega))
  · obtain ⟨i, hi, rfl⟩ := mem_rules n hf
    exact le_trans (cmpA n hn _ i hi) (le_WstarEven_rule n _ _ (by omega))

/-- drop the last tier, odd T = 2m + 5 -/
theorem drop_last_odd (m : ℕ) : WstarEven n (2 * m + 3) ≤ WstarOdd n (2 * m + 3 + 1) := by
  apply WstarL_le; intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · exact le_trans (cmpC_odd n hn m) (le_WstarOdd_rule n _ _ (by omega))
  rcases List.mem_cons.1 hf with rfl | hf
  · have := cmpE_last n hn m
    rw [show 2 * (m + 1) + 2 = 2 * m + 3 + 1 by ring] at this
    exact le_trans this (le_WstarOdd_last n _)
  · obtain ⟨i, hi, rfl⟩ := mem_rules n hf
    exact le_trans (cmpA n hn _ i hi) (le_WstarOdd_rule n _ _ (by omega))

/-- drop the first tier, even T = 2m + 4 -/
theorem drop_first_even (m : ℕ) : WstarOdd (sh n) (2 * m + 2) ≤ WstarEven n (2 * m + 2 + 1) := by
  apply WstarL_le; intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · exact le_trans (cmpD_even n hn m) (le_WstarEven_main n _)
  · obtain ⟨i, hi, rfl⟩ := mem_rules (sh n) hf
    exact le_trans (cmpB n hn _ i hi) (le_WstarEven_rule n _ _ (by omega))

/-- drop the first tier, odd T = 2m + 5 -/
theorem drop_first_odd (m : ℕ) : WstarEven (sh n) (2 * m + 3) ≤ WstarOdd n (2 * m + 3 + 1) := by
  apply WstarL_le; intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · have := cmpD_odd n hn m
    rw [show 2 * (m + 1) + 2 = 2 * m + 3 + 1 by ring] at this
    exact le_trans this (le_WstarOdd_last n _)
  rcases List.mem_cons.1 hf with rfl | hf
  · have := cmpE_first n hn m
    rw [show 2 * (m + 1) + 2 = 2 * m + 3 + 1 by ring] at this
    exact le_trans this (le_WstarOdd_last n _)
  · obtain ⟨i, hi, rfl⟩ := mem_rules (sh n) hf
    exact le_trans (cmpB n hn _ i hi) (le_WstarOdd_rule n _ _ (by omega))

end

/-! ## Proposition S59 -/

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u)
include hn

/-- **Proposition S59, last end**: for every T ≥ 4, W* of the path without its last tier is at most W* of
the path (W* = largest root over all forms, sizes real ≥ 1). -/
theorem S59_last (T : ℕ) (hT : 4 ≤ T) : WstarT n (T - 1) ≤ WstarT n T := by
  rcases Nat.even_or_odd T with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨m, rfl⟩ : ∃ m, T = 2 * m + 4 := ⟨k - 2, by omega⟩
    have h1 : ¬ Odd (2 * m + 4) := Nat.not_odd_iff_even.2 ⟨m + 2, by ring⟩
    have h2 : Odd (2 * m + 4 - 1) := ⟨m + 1, by omega⟩
    unfold WstarT; rw [if_neg h1, if_pos h2, show 2 * m + 4 - 1 - 1 = 2 * m + 2 by omega,
      show 2 * m + 4 - 1 = 2 * m + 2 + 1 by omega]
    exact drop_last_even n hn m
  · obtain ⟨m, rfl⟩ : ∃ m, T = 2 * m + 5 := ⟨k - 2, by omega⟩
    have h1 : Odd (2 * m + 5) := ⟨m + 2, by ring⟩
    have h2 : ¬ Odd (2 * m + 5 - 1) := Nat.not_odd_iff_even.2 ⟨m + 2, by omega⟩
    unfold WstarT; rw [if_pos h1, if_neg h2, show 2 * m + 5 - 1 - 1 = 2 * m + 3 by omega,
      show 2 * m + 5 - 1 = 2 * m + 3 + 1 by omega]
    exact drop_last_odd n hn m

/-- **Proposition S59, first end**: for every T ≥ 4, W* of the path without its first tier is at most W* of
the path. -/
theorem S59_first (T : ℕ) (hT : 4 ≤ T) : WstarT (fun u => n (u + 1)) (T - 1) ≤ WstarT n T := by
  change WstarT (sh n) (T - 1) ≤ WstarT n T
  rcases Nat.even_or_odd T with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨m, rfl⟩ : ∃ m, T = 2 * m + 4 := ⟨k - 2, by omega⟩
    have h1 : ¬ Odd (2 * m + 4) := Nat.not_odd_iff_even.2 ⟨m + 2, by ring⟩
    have h2 : Odd (2 * m + 4 - 1) := ⟨m + 1, by omega⟩
    unfold WstarT; rw [if_neg h1, if_pos h2, show 2 * m + 4 - 1 - 1 = 2 * m + 2 by omega,
      show 2 * m + 4 - 1 = 2 * m + 2 + 1 by omega]
    exact drop_first_even n hn m
  · obtain ⟨m, rfl⟩ : ∃ m, T = 2 * m + 5 := ⟨k - 2, by omega⟩
    have h1 : Odd (2 * m + 5) := ⟨m + 2, by ring⟩
    have h2 : ¬ Odd (2 * m + 5 - 1) := Nat.not_odd_iff_even.2 ⟨m + 2, by omega⟩
    unfold WstarT; rw [if_pos h1, if_neg h2, show 2 * m + 5 - 1 - 1 = 2 * m + 3 by omega,
      show 2 * m + 5 - 1 = 2 * m + 3 + 1 by omega]
    exact drop_first_odd n hn m

/-- iterated, last end: W*(first T' tiers) ≤ W*(first T tiers) for 3 ≤ T' ≤ T -/
theorem S59_prefix (T' T : ℕ) (h3 : 3 ≤ T') (hle : T' ≤ T) : WstarT n T' ≤ WstarT n T := by
  induction T, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ T hT ih =>
    have := S59_last n hn (T + 1) (by omega)
    rw [show T + 1 - 1 = T by omega] at this
    exact le_trans ih this

end

/-- **every contiguous sub-path**: tiers a, …, a + T' - 1 of a T-tier path, T' ≥ 3, a + T' ≤ T -/
theorem S59_sub (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (a T' T : ℕ) (h3 : 3 ≤ T') (hle : a + T' ≤ T) :
    WstarT (fun u => n (u + a)) T' ≤ WstarT n T := by
  induction a generalizing n T with
  | zero => simpa using S59_prefix n hn T' T h3 (by omega)
  | succ a ih =>
    -- drop the first tier of the path n (the sub-path of sh n starts at a)
    have h1 := ih (sh n) (fun u => hn (u + 1)) (T - 1) (by omega)
    have h2 := S59_first n hn T (by omega)
    have e : (fun u => sh n (u + a)) = (fun u => n (u + (a + 1))) := by funext u; simp only [sh_apply]; ring_nf
    rw [e] at h1
    exact le_trans h1 h2

end EL.H1
