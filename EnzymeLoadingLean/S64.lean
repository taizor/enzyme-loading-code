/-
  Phase 05 (A2, B3-B5): the reachable sets of an actual path and the concrete Lemma S64.
    H_0 = H0(n_0),  H_{t+1} = ∪_{i < 37} f_i(H_t) with the 37 letters at the size n_{t+1} of the new tier.
  With a = h_t(u), b = h_t(-u), c1 = n a + max_j (n + [u_j > 0]) u_j, c2 = (n + 1) b - n min(u_1, u_2), n = n_{t+1}:
    h_{t+1}(u) = max(c1, c2)   for every t ≥ 0 and every direction u   (`S64`),
  and h_t(u) ≥ M(u) for t ≥ 1 (`hT_ge_M`).  The base t = 0 → 1 is proved separately (b ≥ M fails on u ≥ 0 there).
-/
import EnzymeLoadingLean.Letters

namespace EL.S64
open EL.Support EL.Cones EL.Letters Finset

/-- the affine map of a letter at the size x -/
noncomputable def letAff (l : LData) (x : ℝ) : Aff := scal (gR l x) (vR l x).1 (vR l x).2

/-- **the reachable sets of an actual path** (tier-dependent: the letters of tier t + 1 use its size n_{t+1}) -/
noncomputable def Ht (n : ℕ → ℝ) : ℕ → Finset Row
  | 0 => H0 (n 0)
  | t + 1 => (univ : Finset (Fin 37)).biUnion (fun i => (Ht n t).image (letAff (L i) (n (t + 1))).app)

theorem Ht_ne (n : ℕ → ℝ) : ∀ t, (Ht n t).Nonempty
  | 0 => H0_nonempty _
  | t + 1 => by
    obtain ⟨v, hv⟩ := Ht_ne n t
    exact ⟨_, mem_biUnion.2 ⟨0, mem_univ _, mem_image_of_mem _ hv⟩⟩

theorem Ht_zero (n : ℕ → ℝ) : Ht n 0 = H0 (n 0) := rfl

/-- the reachable set depends only on the sizes n_0, ..., n_t -/
theorem Ht_congr (n n' : ℕ → ℝ) : ∀ t, (∀ s ≤ t, n s = n' s) → Ht n t = Ht n' t
  | 0, h => by simp [Ht, h 0 le_rfl]
  | t + 1, h => by
    simp only [Ht]; rw [Ht_congr n n' t (fun s hs => h s (by omega)), h (t + 1) le_rfl]

/-- h_t(u) on the actual path -/
noncomputable def hT (n : ℕ → ℝ) (t : ℕ) (u : Row) : ℝ := h (Ht n t) (Ht_ne n t) u

/-- the contribution of the letter i at the step t → t + 1 -/
noncomputable def K (n : ℕ → ℝ) (t : ℕ) (i : Fin 37) (u : Row) : ℝ :=
  |gR (L i) (n (t + 1))| * hT n t (if 0 ≤ gR (L i) (n (t + 1)) then u else -u) + ip u (vR (L i) (n (t + 1)))

theorem ip_comm (a b : Row) : ip a b = ip b a := by unfold ip; ring

/-- the Bellman step on the actual path -/
theorem hT_succ (n : ℕ → ℝ) (t : ℕ) (u : Row) : hT n (t + 1) u = univ.sup' univ_nonempty (fun i => K n t i u) := by
  have hadj : ∀ i, (letAff (L i) (n (t + 1))).adj u = gR (L i) (n (t + 1)) • u := fun i => scal_adj _ _ _ _
  have hK : ∀ i, K n t i u = h (Ht n t) (Ht_ne n t) ((letAff (L i) (n (t + 1))).adj u) + ip u (letAff (L i) (n (t + 1))).off := by
    intro i; rw [hadj, h_scale]; rfl
  apply le_antisymm
  · apply h_le; intro v' hv'
    obtain ⟨i, -, hv'⟩ := mem_biUnion.1 hv'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hv'
    rw [ip_app]
    have h2 := le_h (Ht n t) (Ht_ne n t) ((letAff (L i) (n (t + 1))).adj u) v hv
    have h3 : K n t i u ≤ univ.sup' univ_nonempty (fun i => K n t i u) := le_sup' (fun i => K n t i u) (mem_univ i)
    rw [hK] at h3; linarith
  · apply sup'_le; intro i _
    obtain ⟨v, hv, hveq⟩ := exists_h (Ht n t) (Ht_ne n t) ((letAff (L i) (n (t + 1))).adj u)
    rw [hK, hveq, ← ip_app]
    exact le_h (Ht n (t + 1)) (Ht_ne n (t + 1)) u _ (mem_biUnion.2 ⟨i, mem_univ _, mem_image_of_mem _ hv⟩)

theorem K_le (n : ℕ → ℝ) (t : ℕ) (i : Fin 37) (u : Row) : K n t i u ≤ hT n (t + 1) u := by
  rw [hT_succ]; exact le_sup' (fun i => K n t i u) (mem_univ i)

/-- the two terms of Lemma S64 -/
noncomputable def c1 (n : ℕ → ℝ) (t : ℕ) (u : Row) : ℝ := n (t + 1) * hT n t u + c1t (n (t + 1)) u
noncomputable def c2 (n : ℕ → ℝ) (t : ℕ) (u : Row) : ℝ := (n (t + 1) + 1) * hT n t (-u) - n (t + 1) * mn u

theorem c1t_ge_of_nonneg (x : ℝ) (hx : 1 ≤ x) (u : Row) (h1 : 0 ≤ u.1) (h2 : 0 ≤ u.2) : (x + 1) * Mx u ≤ c1t x u := by
  unfold Mx c1t
  rw [abs_of_nonneg h1, abs_of_nonneg h2, max_eq_left h1, max_eq_left h2]
  rcases le_total u.1 u.2 with h | h
  · rw [max_eq_right h]; exact le_trans (by linarith) (le_max_right _ _)
  · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)

section bounds
variable (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (u : Row)
include hn

/-- every letter of kind neg: K ≤ -g b + (n + 1 + g) M - n m -/
theorem K_neg (i : Fin 37) (hneg : negOK (L i) = true) :
    K n t i u ≤ -gR (L i) (n (t + 1)) * hT n t (-u) + (n (t + 1) + 1 + gR (L i) (n (t + 1))) * Mx u -
      n (t + 1) * mn u := by
  obtain ⟨g0, g1, hv⟩ := negOK_sound (L i) hneg (n (t + 1)) (hn _)
  have hv' := hv u; rw [← ip_comm] at hv'
  unfold K
  rcases eq_or_lt_of_le g0 with h | h
  · rw [h]; simp only [abs_zero, zero_mul, zero_add, neg_zero]; rw [h] at hv'; linarith
  · rw [if_neg (not_le.2 h), abs_of_neg h]; linarith

/-- every letter of kind pos: K ≤ c1 (needs a ≥ 0) -/
theorem K_pos (i : Fin 37) (hpos : posOK (L i) = true) (ha : 0 ≤ hT n t u) : K n t i u ≤ c1 n t u := by
  obtain ⟨g0, g1, hv⟩ := posOK_sound (L i) hpos (n (t + 1)) (hn _)
  have hv' := hv u; rw [← ip_comm] at hv'
  unfold K c1; rw [if_pos g0, abs_of_nonneg g0]
  nlinarith [mul_le_mul_of_nonneg_right g1 ha]

/-- **upper bound, induction step**: with a ≥ 0 and b ≥ M every letter is at most max(c1, c2) -/
theorem K_le_step (i : Fin 37) (ha : 0 ≤ hT n t u) (hb : Mx u ≤ hT n t (-u)) : K n t i u ≤ max (c1 n t u) (c2 n t u) := by
  have hok := L_ok i
  simp only [letterOK, Bool.or_eq_true, Bool.and_eq_true] at hok
  rcases hok with hpos | ⟨hneg, -⟩
  · exact le_trans (K_pos n hn t u i hpos ha) (le_max_left _ _)
  · obtain ⟨g0, g1, -⟩ := negOK_sound (L i) hneg (n (t + 1)) (hn _)
    have := K_neg n hn t u i hneg
    refine le_trans ?_ (le_max_right _ _)
    unfold c2
    nlinarith [mul_le_mul_of_nonneg_left hb g1]

/-- **upper bound, base step t = 0 → 1, u ≥ 0** (a ≥ b + M, b ≥ 0; carriers go to c2, other g ≤ 0 letters have |g| ≤ n) -/
theorem K_le_base (i : Fin 37) (h1 : 0 ≤ u.1) (h2 : 0 ≤ u.2) (hb0 : 0 ≤ hT n t (-u))
    (hab : hT n t (-u) + Mx u ≤ hT n t u) : K n t i u ≤ max (c1 n t u) (c2 n t u) := by
  have hM := Mx_nonneg u
  have hok := L_ok i
  simp only [letterOK, Bool.or_eq_true, Bool.and_eq_true] at hok
  rcases hok with hpos | ⟨hneg, hbase⟩
  · exact le_trans (K_pos n hn t u i hpos (by linarith)) (le_max_left _ _)
  · obtain ⟨g0, g1, -⟩ := negOK_sound (L i) hneg (n (t + 1)) (hn _)
    have hK := K_neg n hn t u i hneg
    have hm : 0 ≤ mn u := le_min h1 h2
    have hx := hn (t + 1)
    rcases hbase with hc | hs
    · -- carrier: g = -(n + 1)
      have hg : gR (L i) (n (t + 1)) = -(n (t + 1) + 1) := by
        simp only [carrier, Bool.and_eq_true, beq_iff_eq] at hc; unfold gR; rw [hc.1, hc.2]; push_cast; ring
      rw [hg] at hK
      refine le_trans ?_ (le_max_right _ _); unfold c2; nlinarith
    · -- |g| ≤ n
      have e := nn1_sound hs hx; push_cast at e
      have hgn : 0 ≤ n (t + 1) + gR (L i) (n (t + 1)) := by unfold gR; linarith
      have hc1 := c1t_ge_of_nonneg (n (t + 1)) hx u h1 h2
      refine le_trans ?_ (le_max_left _ _); unfold c1
      nlinarith [mul_le_mul_of_nonneg_left hab (by linarith : (0 : ℝ) ≤ n (t + 1)),
        mul_nonneg hgn hb0, mul_nonneg (by linarith : 0 ≤ -gR (L i) (n (t + 1))) hM,
        mul_nonneg (by linarith : (0 : ℝ) ≤ n (t + 1)) hm]

/-- **attainment of c1**: the letters C1:01/10, X:01/10 (j = 1) and FC:00/10, X:00/10 (j = 2), ratio +n -/
theorem c1_le : c1 n t u ≤ hT n (t + 1) u := by
  have hx := hn (t + 1)
  have e14 : L 14 = ⟨0, 1, 1, 1, 0, 0⟩ := rfl
  have e32 : L 32 = ⟨0, 1, 0, 1, 0, 0⟩ := rfl
  have e20 : L 20 = ⟨0, 1, 0, 0, 1, 1⟩ := rfl
  have e29 : L 29 = ⟨0, 1, 0, 0, 0, 1⟩ := rfl
  have kv : ∀ i : Fin 37, ∀ l : LData, L i = l → l.gc = 0 → l.gn = 1 →
      K n t i u = n (t + 1) * hT n t u + ip u (vR l (n (t + 1))) := by
    intro i l hl h0 h1; unfold K; rw [hl]
    have hg : gR l (n (t + 1)) = n (t + 1) := by unfold gR; rw [h0, h1]; push_cast; ring
    rw [hg, if_pos (by linarith), abs_of_nonneg (by linarith)]
  have k14 := K_le n t 14 u; have k32 := K_le n t 32 u; have k20 := K_le n t 20 u; have k29 := K_le n t 29 u
  rw [kv 14 _ e14 rfl rfl] at k14; rw [kv 32 _ e32 rfl rfl] at k32
  rw [kv 20 _ e20 rfl rfl] at k20; rw [kv 29 _ e29 rfl rfl] at k29
  simp only [ip, vR] at k14 k32 k20 k29; push_cast at k14 k32 k20 k29
  unfold c1 c1t
  apply add_le_of_le_sub_left
  apply max_le
  · rcases le_total u.1 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · rcases le_total u.2 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

/-- **attainment of c2**: the carriers C0:10/00, C0:10/01 (g = -(n + 1)) -/
theorem c2_le : c2 n t u ≤ hT n (t + 1) u := by
  have hx := hn (t + 1)
  have e6 : L 6 = ⟨-1, -1, 0, 0, 0, -1⟩ := rfl
  have e7 : L 7 = ⟨-1, -1, 0, -1, 0, 0⟩ := rfl
  have kv : ∀ i : Fin 37, ∀ l : LData, L i = l → l.gc = -1 → l.gn = -1 →
      K n t i u = (n (t + 1) + 1) * hT n t (-u) + ip u (vR l (n (t + 1))) := by
    intro i l hl h0 h1; unfold K; rw [hl]
    have hg : gR l (n (t + 1)) = -(n (t + 1) + 1) := by unfold gR; rw [h0, h1]; push_cast; ring
    rw [hg, if_neg (by linarith), abs_of_neg (by linarith)]; ring
  have k6 := K_le n t 6 u; have k7 := K_le n t 7 u
  rw [kv 6 _ e6 rfl rfl] at k6; rw [kv 7 _ e7 rfl rfl] at k7
  simp only [ip, vR] at k6 k7; push_cast at k6 k7
  unfold c2 mn
  rcases le_total u.1 u.2 with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- once every letter is below max(c1, c2), Lemma S64 holds at (t, u) -/
theorem S64_of_le (hK : ∀ i, K n t i u ≤ max (c1 n t u) (c2 n t u)) :
    hT n (t + 1) u = max (c1 n t u) (c2 n t u) := by
  apply le_antisymm
  · rw [hT_succ]; exact sup'_le _ _ (fun i _ => hK i)
  · exact max_le (c1_le n hn t u) (c2_le n hn t u)

end bounds

/-! ### the base H_0 -/

section base
variable (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (u : Row)
include hn

theorem hT0_nonneg : 0 ≤ hT n 0 u := by
  have := le_h (Ht n 0) (Ht_ne n 0) u (0, 0) (by simp [Ht, H0])
  unfold hT; simpa [ip] using this

/-- off u ≥ 0, one point of H_0 gives b = h_0(-u) ≥ M(u) -/
theorem hT0_neg_ge (hu : ¬ (0 ≤ u.1 ∧ 0 ≤ u.2)) : Mx u ≤ hT n 0 (-u) := by
  have hN := hn 0
  have mem : ∀ p ∈ ({(n 0, -n 0), (-n 0, n 0), (1, 0), (0, 1)} : Finset Row), ip (-u) p ≤ hT n 0 (-u) := by
    intro p hp; apply le_h; simp only [Ht, H0, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨x, y⟩ := u
  simp only [not_and_or, not_le] at hu
  simp only [Mx, ip, Prod.fst_neg, Prod.snd_neg] at mem ⊢
  have m1 := mem (n 0, -n 0) (by simp); have m2 := mem (-n 0, n 0) (by simp)
  have m3 := mem (1, 0) (by simp); have m4 := mem (0, 1) (by simp)
  simp only at m1 m2 m3 m4
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exfalso; rcases hu with h | h <;> linarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]; apply max_le <;> nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]; apply max_le <;> nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]; apply max_le <;> linarith

/-- on u ≥ 0: a = h_0(u) ≥ b + M with b = h_0(-u) -/
theorem hT0_pos_ge (h1 : 0 ≤ u.1) (h2 : 0 ≤ u.2) : hT n 0 (-u) + Mx u ≤ hT n 0 u := by
  have hN := hn 0
  obtain ⟨x, y⟩ := u
  simp only at h1 h2
  have hmem : ∀ p ∈ H0 (n 0), ip (x, y) p ≤ hT n 0 (x, y) := fun p hp => le_h _ _ _ p hp
  have hpa := hmem (n 0 + 1, -n 0) (by simp [H0]); have hpb := hmem (-n 0, n 0 + 1) (by simp [H0])
  simp only [ip] at hpa hpb
  have hb : hT n 0 (-(x, y)) ≤ hT n 0 (x, y) - Mx (x, y) := by
    apply h_le; intro p hp
    simp only [Ht, H0, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Mx, abs_of_nonneg h1, abs_of_nonneg h2]
    rcases le_total y x with hxy | hxy
    · rw [max_eq_left hxy]
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ip] <;> nlinarith
    · rw [max_eq_right hxy]
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ip] <;> nlinarith
  linarith

end base

/-! ### Lemma S64 on every actual path -/

theorem M_le_c2 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (u : Row) (hb : Mx u ≤ hT n t (-u)) : Mx u ≤ c2 n t u := by
  have hx := hn (t + 1); have := mn_le_Mx u
  unfold c2; nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ n (t + 1) + 1)]

/-- **Lemma S64 (concrete)** together with the invariant h_{t+1} ≥ M, for every t -/
theorem S64_and_ge (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) :
    ∀ t, (∀ u, hT n (t + 1) u = max (c1 n t u) (c2 n t u)) ∧ (∀ u, Mx u ≤ hT n (t + 1) u)
  | 0 => by
    have eq : ∀ u, hT n 1 u = max (c1 n 0 u) (c2 n 0 u) := by
      intro u
      by_cases hu : 0 ≤ u.1 ∧ 0 ≤ u.2
      · exact S64_of_le n hn 0 u (fun i => K_le_base n hn 0 u i hu.1 hu.2 (hT0_nonneg n hn _) (hT0_pos_ge n hn u hu.1 hu.2))
      · exact S64_of_le n hn 0 u (fun i => K_le_step n hn 0 u i (hT0_nonneg n hn u) (hT0_neg_ge n hn u hu))
    refine ⟨eq, fun u => ?_⟩
    rw [eq]
    by_cases hu : 0 ≤ u.1 ∧ 0 ≤ u.2
    · refine le_trans ?_ (le_max_left _ _)
      have := c1t_ge_of_nonneg (n 1) (hn 1) u hu.1 hu.2
      have := hT0_nonneg n hn u; have := Mx_nonneg u; have := hn 1
      unfold c1; simp only [zero_add] at *; nlinarith
    · exact le_trans (M_le_c2 n hn 0 u (hT0_neg_ge n hn u hu)) (le_max_right _ _)
  | t + 1 => by
    obtain ⟨-, ge⟩ := S64_and_ge n hn t
    have hb : ∀ u, Mx u ≤ hT n (t + 1) (-u) := fun u => by have := ge (-u); rwa [Mx_neg] at this
    have eq : ∀ u, hT n (t + 2) u = max (c1 n (t + 1) u) (c2 n (t + 1) u) := fun u =>
      S64_of_le n hn (t + 1) u (fun i => K_le_step n hn (t + 1) u i (le_trans (Mx_nonneg u) (ge u)) (hb u))
    exact ⟨eq, fun u => by rw [eq]; exact le_trans (M_le_c2 n hn (t + 1) u (hb u)) (le_max_right _ _)⟩

/-- **Lemma S64**: h_{t+1}(u) = max(n a + max_j (n + [u_j > 0]) u_j, (n + 1) b - n min(u_1, u_2)), n = n_{t+1} -/
theorem S64_eq (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (u : Row) :
    hT n (t + 1) u = max (n (t + 1) * hT n t u + c1t (n (t + 1)) u)
      ((n (t + 1) + 1) * hT n t (-u) - n (t + 1) * mn u) :=
  (S64_and_ge n hn t).1 u

/-- h_t(u) ≥ M(u) for t ≥ 1 -/
theorem hT_ge_M (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (u : Row) : Mx u ≤ hT n (t + 1) u := (S64_and_ge n hn t).2 u

/-- mirror symmetry of every reachable set: (x, y) ∈ H_t ⇒ (y, x) ∈ H_t (the letter set is closed under the mirror) -/
def swapR (v : Row) : Row := (v.2, v.1)

end EL.S64
