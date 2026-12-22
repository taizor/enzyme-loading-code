/-
  Phase 28: Proposition S91, (C1): the U term of the class that rises at L - 2, by the cone reduction of S91UDef.

  * `base_C1p`: (C1) at the cut L - 3 of the 42 base vectors (21 certified parts, `cert_all`, and their mirrors).
  * `memU_C1p`: a vector in a U triangle has (C1) (Cramer's rule with nonnegative coefficients).
  * `piece_C1p`: the pieces B_p(r) g with a U triangle have (C1).
  * `part_C1p`: on the pieces route, the part B_p(r) u_p(s, e) of the U part has (C1) (the Cramer combination of the
    part triangle of S91KPData; a vertex without a piece has a zero coefficient).
  * `S91_U_route`: for T ≥ 4, W ≥ W* and every tail outside the exceptional list of its rise, the U term of every word
    is ≥ 0; with `S91_KP`, the class value is ≥ 0 (`S91_class_route`).
  * `S91_U_exc`: the same for an exceptional tail with a checked U triangle (`excAllR`).
-/
import EnzymeLoadingLean.S91KP
import EnzymeLoadingLean.S91UCheck

namespace EL.S91
open EL EL.S88 EL.Deriv EL.Kron EL.Tails EL.TailCov EL.Cone EL.PrefixKP EL.Path EL.S82 EL.S91U

/-! ### the Kronecker tests of the U box -/

theorem chkU_sound (e : KE) (h : chkU e = true) (a b c W : ℝ) (hD : Dom a b c W) : 0 ≤ evR (yv a b c W) e := by
  simp only [chkU, boundU, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hdg, hH⟩, hk⟩ := h
  exact tree_cnV img himg SU wU (by decide) e (by decide) hdg hH hk _ (xv_nonneg a b c W hD)

theorem posU_sound (e : KE) (h : posU e = true) (a b c W : ℝ) (hD : Dom a b c W) : 0 < evR (yv a b c W) e := by
  simp only [posU, boundU, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hdg, hH⟩, hk⟩ := h
  exact tree_posV img himg SU wU (by decide) e (by decide) hdg hH hk _ (xv_nonneg a b c W hD)

/-! ### the base vectors -/

noncomputable def bv (i j : Nat) (a b c W : ℝ) : ℝ := Poly.eval (v3 a b c W) (bvP i j)

theorem evR_bvT (a b c W : ℝ) (i j : Nat) : evR (yv a b c W) (bvT i j) = bv i j a b c W := by
  simp only [bvT, evR, yv3, bv]

theorem v3_eq (a b c W : ℝ) : v3 a b c W = val4 a b c W := by funext j; simp only [v3, val4]

set_option maxRecDepth 100000 in
theorem baseV_len : S91UData.baseV.length = 42 := by decide +kernel

theorem bvP_out (i j : Nat) (hi : 42 ≤ i) : bvP i j = [] := by
  have hL : S91UData.baseV.getD i [] = [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [baseV_len]; omega)]; rfl
  unfold bvP; rw [hL]; rfl

/-- (C1) of every base vector at the actual point (a, b, c) = (n_{m+1}, n_{m+2}, n_{m+3}) -/
theorem base_C1p (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (i : Nat) :
    C1p n W m (bv i 0 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (bv i 1 (n (m + 1)) (n (m + 2)) (n (m + 3)) W)
      (bv i 2 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) := by
  have hb := base_ok
  simp only [baseOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hb
  obtain ⟨-, hb⟩ := hb
  have cert : ∀ i < 21, C1p n W m (Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (bUd i).sf)
      (Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (bUd i).s1)
      (Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (bUd i).s2) :=
    fun i hi => C1p_of_stmt (bUd i) (stmt_of_certs _ _ (cert_all i hi)) n hn m W hW
  by_cases h1 : i < 21
  · obtain ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, -⟩, -⟩, -⟩ := hb i h1
    simp only [bv, v3_eq, same_sound _ _ _ e0, same_sound _ _ _ e1, same_sound _ _ _ e2]
    exact cert i h1
  by_cases h2 : i < 42
  · obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, f0⟩, f1⟩, f2⟩ := hb (i - 21) (by omega)
    have ei : 21 + (i - 21) = i := by omega
    rw [ei] at f0 f1 f2
    simp only [bv, v3_eq, same_sound _ _ _ f0, same_sound _ _ _ f1, same_sound _ _ _ f2]
    exact C1p_mirror _ _ _ _ _ _ (cert (i - 21) (by omega))
  · simp only [bv, bvP_out i _ (by omega), Poly.eval]
    exact C1p_zero n W m

/-! ### membership in a U triangle -/

theorem memU_C1p (n : ℕ → ℝ) (W : ℝ) (m : ℕ) (a b c : ℝ) (hD : Dom a b c W) (chk : KE → Bool)
    (hchk : ∀ e, chk e = true → 0 ≤ evR (yv a b c W) e) (v : Nat → KE) (t : Nat) (h : memU chk v t = true)
    (hB : ∀ i, C1p n W m (bv i 0 a b c W) (bv i 1 a b c W) (bv i 2 a b c W)) :
    C1p n W m (evR (yv a b c W) (v 0)) (evR (yv a b c W) (v 1)) (evR (yv a b c W) (v 2)) := by
  simp only [memU, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht, h1⟩, h2⟩, h3⟩ := h
  have hT := List.all_eq_true.1 utri_all t (List.mem_range.2 ht)
  simp only [utriOK] at hT
  generalize utriT t = q at h1 h2 h3 hT
  obtain ⟨i, j, k, o⟩ := q
  simp only at h1 h2 h3 hT
  have hD0 := posU_sound _ hT a b c W hD
  have n1 := hchk _ h1
  have n2 := hchk _ h2
  have n3 := hchk _ h3
  simp only [evR_orE, evR_det3T, evR_bvT] at hD0 n1 n2 n3
  intro y hy
  have X1 := hB i y hy
  have X2 := hB j y hy
  have X3 := hB k y hy
  have key := cramerL 1 y.1 y.2 (evR (yv a b c W) (v 0)) (evR (yv a b c W) (v 1)) (evR (yv a b c W) (v 2))
    (bv i 0 a b c W) (bv i 1 a b c W) (bv i 2 a b c W) (bv j 0 a b c W) (bv j 1 a b c W) (bv j 2 a b c W)
    (bv k 0 a b c W) (bv k 1 a b c W) (bv k 2 a b c W)
  simp only [one_mul] at key
  refine finish3 _ _ _ _ _ _ _ _ key X1 X2 X3 ?_
  cases o
  · right; simp at hD0 n1 n2 n3; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; simp at hD0 n1 n2 n3; exact ⟨hD0, n1, n2, n3⟩

/-! ### the pieces -/

noncomputable def Bu (r p i j : Nat) (a W : ℝ) : ℝ := Poly.eval (xs a W) (ubE r p i j)

theorem evR_pcT (a b c W : ℝ) (r p g i : Nat) :
    evR (yv a b c W) (pcT r p g i) =
      Bu r p i 0 a W * gv p g 0 b c W + Bu r p i 1 a W * gv p g 1 b c W + Bu r p i 2 a W * gv p g 2 b c W := by
  simp only [pcT, evR_sumE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evR, yv0, evR_gT, Bu]; ring

set_option maxRecDepth 100000 in
theorem ptab_len : ∀ p < 3, (S91UData.ptab.getD p []).length = 144 := by decide +kernel

set_option maxRecDepth 100000 in
theorem ptab_len2 : ∀ p < 3, ∀ r < 144, ((S91UData.ptab.getD p []).getD r []).length ≤ 14 := by decide +kernel

theorem pt_out (p r g : Nat) (hp : p < 3) (hr : 144 ≤ r) : pt p r g = 0 := by
  have hL : (S91UData.ptab.getD p []).getD r [] = [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [ptab_len p hp]; omega)]; rfl
  unfold pt; rw [hL]; rfl

/-- a piece with a U triangle has (C1) -/
theorem piece_C1p (n : ℕ → ℝ) (W : ℝ) (m : ℕ) (a b c : ℝ) (hD : Dom a b c W)
    (hB : ∀ i, C1p n W m (bv i 0 a b c W) (bv i 1 a b c W) (bv i 2 a b c W)) (p r g : Nat) (hp : p < 3)
    (hpt : pt p r g ≠ 0) :
    C1p n W m (evR (yv a b c W) (pcT r p g 0)) (evR (yv a b c W) (pcT r p g 1)) (evR (yv a b c W) (pcT r p g 2)) := by
  have hr : r < 144 := by by_contra hc; exact hpt (pt_out p r g hp (by omega))
  have hg : g < 14 := by
    by_contra hc
    apply hpt; unfold pt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by have := ptab_len2 p hp r hr; omega)]; rfl
  have h := List.all_eq_true.1 (pieces_all p r hp hr) g (List.mem_range.2 hg)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h hpt
  · exact memU_C1p n W m a b c hD chkU (fun e he => chkU_sound e he a b c W hD) _ _ h hB

/-! ### the parts on the pieces route -/

theorem prowOf_getD (r p : Nat) (hp : p < 3) :
    (prowOf r).getD p [] = match (S91UData.urepH.getD r []).getD p none with
      | none => []
      | some r' => (S91UData.ptab.getD p []).getD r' [] := by
  unfold prowOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]; rfl

theorem divmod33 (s e : Nat) (he : e < 33) : (33 * s + e) / 33 = s ∧ (33 * s + e) % 33 = e := by omega

/-- the part p of the U part of the tail (r, s, e), entry i -/
noncomputable def qv (r s e p i : Nat) (a b c W : ℝ) : ℝ :=
  Bu r p i 0 a W * uv s e p 0 b c W + Bu r p i 1 a W * uv s e p 1 b c W + Bu r p i 2 a W * uv s e p 2 b c W

/-- **a part on the pieces route has (C1)** -/
theorem part_C1p (n : ℕ → ℝ) (W : ℝ) (m : ℕ) (a b c : ℝ) (hD : Dom a b c W)
    (hB : ∀ i, C1p n W m (bv i 0 a b c W) (bv i 1 a b c W) (bv i 2 a b c W)) (r s e p : Nat) (hr : r < 144)
    (hs : s < 28) (he : e < 33) (hp : p < 3)
    (hR : routeRow (S91UData.urepH.getD r []) (prowOf r) (S91UData.pmemH.getD (33 * s + e) [])
      (S91UData.zH.getD (33 * s + e) []) = true) :
    C1p n W m (qv r s e p 0 a b c W) (qv r s e p 1 a b c W) (qv r s e p 2 a b c W) := by
  have hu := List.all_eq_true.1 urep_all r (List.mem_range.2 hr)
  simp only [urepOK, List.all_eq_true, List.mem_range] at hu
  have hu' := hu p hp
  have hR' := List.all_eq_true.1 hR p (List.mem_range.2 hp)
  rw [prowOf_getD r p hp] at hR'
  cases hq : (S91UData.urepH.getD r []).getD p none with
  | none =>
    rw [hq] at hu'
    simp only [List.all_eq_true, List.mem_range] at hu'
    have hz : ∀ i < 3, ∀ j < 3, Bu r p i j a W = 0 := fun i hi j hj => isZ_sound _ _ (hu' i hi j hj)
    have e0 : ∀ i < 3, qv r s e p i a b c W = 0 := by
      intro i hi; simp [qv, hz i hi 0 (by norm_num), hz i hi 1 (by norm_num), hz i hi 2 (by norm_num)]
    rw [e0 0 (by norm_num), e0 1 (by norm_num), e0 2 (by norm_num)]; exact C1p_zero n W m
  | some r' =>
    rw [hq] at hu' hR'
    simp only [List.all_eq_true, List.mem_range] at hu' hR'
    have hBB : ∀ i < 3, ∀ j < 3, Bu r p i j a W = Bu r' p i j a W := fun i hi j hj => same_sound _ _ _ (hu' i hi j hj)
    -- the part triangle of (s, e, p)
    have hm := pmem_all s e hs he
    simp only [pmemOK, List.all_eq_true, List.mem_range] at hm
    have hm1 := hm p hp
    have hz := zero_all (33 * s + e) (by omega)
    simp only [zeroOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hz
    obtain ⟨ds, de⟩ := divmod33 s e he
    rw [ds, de] at hz
    generalize ht0 : (S91UData.pmemH.getD (33 * s + e) []).getD p 0 = t at hm1 hR'
    simp only [pmemOK1, Bool.and_eq_true, decide_eq_true_eq] at hm1
    obtain ⟨⟨⟨⟨ht, hqp⟩, hN1⟩, hN2⟩, hN3⟩ := hm1
    have hT := List.all_eq_true.1 ptri_all t (List.mem_range.2 ht)
    simp only [ptriOK] at hT
    have hzv : ∀ v < 3, (3 * p + v) ∈ S91UData.zH.getD (33 * s + e) [] → 0 ≤ -evR (yv a b c W) (numT s e p v) := by
      intro v hv hmem
      have := (hz _ hmem).2
      have e1 : (3 * p + v) / 3 = p := by omega
      have e2 : (3 * p + v) % 3 = v := by omega
      rw [e1, e2] at this
      have := chkE_sound _ this a b c W hD
      simp only [evR_negE _ _ (fun k => ev_cP k _)] at this; exact this
    simp only [numT, ht0] at hzv
    simp only [vtxT] at hR'
    generalize ptriT t = q at hqp hN1 hN2 hN3 hT hR' hzv
    obtain ⟨p', i, j, k, o⟩ := q
    simp only at hqp hN1 hN2 hN3 hT hR' hzv
    subst hqp
    have hD0 := posE_sound _ hT a b c W hD
    have n1 := chkE_sound _ hN1 a b c W hD
    have n2 := chkE_sound _ hN2 a b c W hD
    have n3 := chkE_sound _ hN3 a b c W hD
    simp only [evR_orE, evR_det3T, evR_uT, evR_gT] at hD0 n1 n2 n3 hzv
    -- the three vertices: a piece with (C1), or a zero coefficient
    have vert : ∀ (g : Nat) (N : ℝ), 0 ≤ N → ((S91UData.ptab.getD p' []).getD r' []).getD g 0 ≠ 0 ∨ N = 0 →
        C1p n W m (N * evR (yv a b c W) (pcT r' p' g 0)) (N * evR (yv a b c W) (pcT r' p' g 1))
          (N * evR (yv a b c W) (pcT r' p' g 2)) := by
      intro g N hN h
      rcases h with h | h
      · have := piece_C1p n W m a b c hD hB p' r' g hp h
        have := C1p_comb n W m N 0 hN le_rfl _ _ _ 0 0 0 this (C1p_zero n W m)
        simpa using this
      · subst h; simpa using C1p_zero n W m
    set sg : ℝ := if o then 1 else -1 with hsg
    have v1 := vert i _ n1 (by
      have h0 := hR' 0 (by norm_num)
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h0
      norm_num at h0
      rcases h0 with h | h
      · left; exact h
      · right; have := hzv 0 (by norm_num) (by simpa using h)
        simp only [if_pos, if_neg, ite_true, ite_false, if_true, if_false, show (0:Nat) = 0 from rfl, show ¬ ((1:Nat) = 0) from by decide, show ¬ ((2:Nat) = 0) from by decide, show (1:Nat) = 1 from rfl, show ¬ ((2:Nat) = 1) from by decide, true_and, Nat.one_ne_zero, OfNat.ofNat_ne_zero, reduceIte, ↓reduceIte] at this
        rw [evR_orE a b c W, evR_det3T a b c W] at this
        simp only [evR_uT, evR_gT, ← hsg] at this; linarith)
    have v2 := vert j _ n2 (by
      have h0 := hR' 1 (by norm_num)
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h0
      norm_num at h0
      rcases h0 with h | h
      · left; exact h
      · right; have := hzv 1 (by norm_num) (by simpa using h)
        simp only [if_pos, if_neg, ite_true, ite_false, if_true, if_false, show (0:Nat) = 0 from rfl, show ¬ ((1:Nat) = 0) from by decide, show ¬ ((2:Nat) = 0) from by decide, show (1:Nat) = 1 from rfl, show ¬ ((2:Nat) = 1) from by decide, true_and, Nat.one_ne_zero, OfNat.ofNat_ne_zero, reduceIte, ↓reduceIte] at this
        rw [evR_orE a b c W, evR_det3T a b c W] at this
        simp only [evR_uT, evR_gT, ← hsg] at this; linarith)
    have v3' := vert k _ n3 (by
      have h0 := hR' 2 (by norm_num)
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h0
      norm_num at h0
      rcases h0 with h | h
      · left; exact h
      · right; have := hzv 2 (by norm_num) (by simpa using h)
        simp only [if_pos, if_neg, ite_true, ite_false, if_true, if_false, show (0:Nat) = 0 from rfl, show ¬ ((1:Nat) = 0) from by decide, show ¬ ((2:Nat) = 0) from by decide, show (1:Nat) = 1 from rfl, show ¬ ((2:Nat) = 1) from by decide, true_and, Nat.one_ne_zero, OfNat.ofNat_ne_zero, reduceIte, ↓reduceIte] at this
        rw [evR_orE a b c W, evR_det3T a b c W] at this
        simp only [evR_uT, evR_gT, ← hsg] at this; linarith)
    intro y hy
    have X1 := v1 y hy
    have X2 := v2 y hy
    have X3 := v3' y hy
    simp only [evR_pcT] at X1 X2 X3
    have hq0 : ∀ i' < 3, qv r s e p' i' a b c W =
        Bu r' p' i' 0 a W * uv s e p' 0 b c W + Bu r' p' i' 1 a W * uv s e p' 1 b c W +
          Bu r' p' i' 2 a W * uv s e p' 2 b c W := by
      intro i' hi'; simp only [qv, hBB i' hi' 0 (by norm_num), hBB i' hi' 1 (by norm_num), hBB i' hi' 2 (by norm_num)]
    rw [hq0 0 (by norm_num), hq0 1 (by norm_num), hq0 2 (by norm_num)]
    have hpos : 0 < sg * rdet3 (gv p' i 0 b c W) (gv p' i 1 b c W) (gv p' i 2 b c W) (gv p' j 0 b c W)
        (gv p' j 1 b c W) (gv p' j 2 b c W) (gv p' k 0 b c W) (gv p' k 1 b c W) (gv p' k 2 b c W) := hD0
    refine nonneg_of_mul_nonneg_right ?_ hpos
    have key : (sg * rdet3 (gv p' i 0 b c W) (gv p' i 1 b c W) (gv p' i 2 b c W) (gv p' j 0 b c W)
        (gv p' j 1 b c W) (gv p' j 2 b c W) (gv p' k 0 b c W) (gv p' k 1 b c W) (gv p' k 2 b c W)) *
        ((Bu r' p' 0 0 a W * uv s e p' 0 b c W + Bu r' p' 0 1 a W * uv s e p' 1 b c W +
            Bu r' p' 0 2 a W * uv s e p' 2 b c W) +
          y.1 * (Bu r' p' 1 0 a W * uv s e p' 0 b c W + Bu r' p' 1 1 a W * uv s e p' 1 b c W +
            Bu r' p' 1 2 a W * uv s e p' 2 b c W) +
          y.2 * (Bu r' p' 2 0 a W * uv s e p' 0 b c W + Bu r' p' 2 1 a W * uv s e p' 1 b c W +
            Bu r' p' 2 2 a W * uv s e p' 2 b c W)) =
        (sg * rdet3 (uv s e p' 0 b c W) (uv s e p' 1 b c W) (uv s e p' 2 b c W) (gv p' j 0 b c W)
          (gv p' j 1 b c W) (gv p' j 2 b c W) (gv p' k 0 b c W) (gv p' k 1 b c W) (gv p' k 2 b c W) *
          (Bu r' p' 0 0 a W * gv p' i 0 b c W + Bu r' p' 0 1 a W * gv p' i 1 b c W +
            Bu r' p' 0 2 a W * gv p' i 2 b c W) +
          y.1 * (sg * rdet3 (uv s e p' 0 b c W) (uv s e p' 1 b c W) (uv s e p' 2 b c W) (gv p' j 0 b c W)
          (gv p' j 1 b c W) (gv p' j 2 b c W) (gv p' k 0 b c W) (gv p' k 1 b c W) (gv p' k 2 b c W) *
          (Bu r' p' 1 0 a W * gv p' i 0 b c W + Bu r' p' 1 1 a W * gv p' i 1 b c W +
            Bu r' p' 1 2 a W * gv p' i 2 b c W)) +
          y.2 * (sg * rdet3 (uv s e p' 0 b c W) (uv s e p' 1 b c W) (uv s e p' 2 b c W) (gv p' j 0 b c W)
          (gv p' j 1 b c W) (gv p' j 2 b c W) (gv p' k 0 b c W) (gv p' k 1 b c W) (gv p' k 2 b c W) *
          (Bu r' p' 2 0 a W * gv p' i 0 b c W + Bu r' p' 2 1 a W * gv p' i 1 b c W +
            Bu r' p' 2 2 a W * gv p' i 2 b c W))) +
        (sg * rdet3 (gv p' i 0 b c W) (gv p' i 1 b c W) (gv p' i 2 b c W) (uv s e p' 0 b c W)
          (uv s e p' 1 b c W) (uv s e p' 2 b c W) (gv p' k 0 b c W) (gv p' k 1 b c W) (gv p' k 2 b c W) *
          (Bu r' p' 0 0 a W * gv p' j 0 b c W + Bu r' p' 0 1 a W * gv p' j 1 b c W +
            Bu r' p' 0 2 a W * gv p' j 2 b c W) +
          y.1 * (sg * rdet3 (gv p' i 0 b c W) (gv p' i 1 b c W) (gv p' i 2 b c W) (uv s e p' 0 b c W)
          (uv s e p' 1 b c W) (uv s e p' 2 b c W) (gv p' k 0 b c W) (gv p' k 1 b c W) (gv p' k 2 b c W) *
          (Bu r' p' 1 0 a W * gv p' j 0 b c W + Bu r' p' 1 1 a W * gv p' j 1 b c W +
            Bu r' p' 1 2 a W * gv p' j 2 b c W)) +
          y.2 * (sg * rdet3 (gv p' i 0 b c W) (gv p' i 1 b c W) (gv p' i 2 b c W) (uv s e p' 0 b c W)
          (uv s e p' 1 b c W) (uv s e p' 2 b c W) (gv p' k 0 b c W) (gv p' k 1 b c W) (gv p' k 2 b c W) *
          (Bu r' p' 2 0 a W * gv p' j 0 b c W + Bu r' p' 2 1 a W * gv p' j 1 b c W +
            Bu r' p' 2 2 a W * gv p' j 2 b c W))) +
        (sg * rdet3 (gv p' i 0 b c W) (gv p' i 1 b c W) (gv p' i 2 b c W) (gv p' j 0 b c W)
          (gv p' j 1 b c W) (gv p' j 2 b c W) (uv s e p' 0 b c W) (uv s e p' 1 b c W) (uv s e p' 2 b c W) *
          (Bu r' p' 0 0 a W * gv p' k 0 b c W + Bu r' p' 0 1 a W * gv p' k 1 b c W +
            Bu r' p' 0 2 a W * gv p' k 2 b c W) +
          y.1 * (sg * rdet3 (gv p' i 0 b c W) (gv p' i 1 b c W) (gv p' i 2 b c W) (gv p' j 0 b c W)
          (gv p' j 1 b c W) (gv p' j 2 b c W) (uv s e p' 0 b c W) (uv s e p' 1 b c W) (uv s e p' 2 b c W) *
          (Bu r' p' 1 0 a W * gv p' k 0 b c W + Bu r' p' 1 1 a W * gv p' k 1 b c W +
            Bu r' p' 1 2 a W * gv p' k 2 b c W)) +
          y.2 * (sg * rdet3 (gv p' i 0 b c W) (gv p' i 1 b c W) (gv p' i 2 b c W) (gv p' j 0 b c W)
          (gv p' j 1 b c W) (gv p' j 2 b c W) (uv s e p' 0 b c W) (uv s e p' 1 b c W) (uv s e p' 2 b c W) *
          (Bu r' p' 2 0 a W * gv p' k 0 b c W + Bu r' p' 2 1 a W * gv p' k 1 b c W +
            Bu r' p' 2 2 a W * gv p' k 2 b c W))) := by
      unfold rdet3; ring
    rw [key]
    have e1 := X1; have e2 := X2; have e3 := X3
    linarith

/-! ### the walk -/

theorem walk_sound (xo : Nat → Nat → Bool) (ur : List (Option Nat)) (prow : List (List Nat)) :
    ∀ (ms zs : List (List Nat)) (ex : List (Nat × Nat)) (k0 : Nat), walk xo ur prow ms zs ex k0 = true →
      ∀ j, j < ms.length → j < zs.length →
        (∃ h, (k0 + j, h) ∈ ex ∧ xo (k0 + j) h = true) ∨ routeRow ur prow (ms.getD j []) (zs.getD j []) = true := by
  intro ms
  induction ms with
  | nil => intro zs ex k0 _ j hj; simp at hj
  | cons m ms ih =>
    intro zs ex k0 hw j hj hj'
    cases zs with
    | nil => simp at hj'
    | cons z zs =>
      cases ex with
      | nil =>
        simp only [walk, Bool.and_eq_true] at hw
        cases j with
        | zero => right; simpa using hw.1
        | succ j =>
          rcases ih zs [] (k0 + 1) hw.2 j (by simpa using hj) (by simpa using hj') with h | h
          · simp at h
          · right; simpa using h
      | cons q rest =>
        obtain ⟨k', h⟩ := q
        simp only [walk] at hw
        by_cases hk : k' = k0
        · subst hk
          simp only [beq_self_eq_true, if_true, Bool.and_eq_true] at hw
          cases j with
          | zero => left; exact ⟨h, by simp, by simpa using hw.1⟩
          | succ j =>
            rcases ih zs rest (k' + 1) hw.2 j (by simpa using hj) (by simpa using hj') with ⟨h', hm, hx⟩ | h'
            · left; refine ⟨h', ?_, ?_⟩
              · have : k' + (j + 1) = k' + 1 + j := by omega
                rw [this]; exact List.mem_cons_of_mem _ hm
              · have : k' + (j + 1) = k' + 1 + j := by omega
                rw [this]; exact hx
            · right; simpa using h'
        · have hne : (k' == k0) = false := by simpa using hk
          simp only [hne, Bool.false_eq_true, if_false, Bool.and_eq_true] at hw
          cases j with
          | zero => right; simpa using hw.1
          | succ j =>
            rcases ih zs ((k', h) :: rest) (k0 + 1) hw.2 j (by simpa using hj) (by simpa using hj') with
              ⟨h', hm, hx⟩ | h'
            · left; refine ⟨h', ?_, ?_⟩
              · have : k0 + (j + 1) = k0 + 1 + j := by omega
                rw [this]; exact hm
              · have : k0 + (j + 1) = k0 + 1 + j := by omega
                rw [this]; exact hx
            · right; simpa using h'

/-! ### the U part of a tail -/

/-- the U vector of the tail (r, s, e) is the sum of its three parts -/
theorem tail_parts (r s e i : Nat) (a b c W : ℝ) :
    tailR r s e (1 + i) a b c W = qv r s e 0 i a b c W + qv r s e 1 i a b c W + qv r s e 2 i a b c W := by
  simp only [tailR, lev2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, qv, Bu, ubE, uv, ev]
  norm_num; ring

theorem evR_utT (a b c W : ℝ) (r s e i : Nat) : evR (yv a b c W) (utT r s e i) = tailR r s e (1 + i) a b c W := by
  simp only [utT, tailR, evR_sumE, evR, yv0, evR_v2T, ev]

/-- **(C1) of the U part of a tail**: on the pieces route, or with a checked U triangle -/
theorem tail_C1p (n : ℕ → ℝ) (W : ℝ) (m : ℕ) (a b c : ℝ) (hD : Dom a b c W)
    (hB : ∀ i, C1p n W m (bv i 0 a b c W) (bv i 1 a b c W) (bv i 2 a b c W)) (r s e : Nat) (hr : r < 144)
    (hs : s < 28) (he : e < 33)
    (hx : (∀ h, (33 * s + e, h) ∉ S91UData.excH.getD r []) ∨
      ∃ h, 0 < h ∧ (33 * s + e, h) ∈ S91UData.excH.getD r [] ∧ excAllR r = true) :
    C1p n W m (tailR r s e 1 a b c W) (tailR r s e 2 a b c W) (tailR r s e 3 a b c W) := by
  have e1 := tail_parts r s e 0 a b c W
  have e2 := tail_parts r s e 1 a b c W
  have e3 := tail_parts r s e 2 a b c W
  norm_num at e1 e2 e3
  rcases hx with hx | ⟨h, hh, hm, hall⟩
  · have hw := walk_sound _ _ _ _ _ _ _ (List.all_eq_true.1 route_all r (List.mem_range.2 hr)) (33 * s + e)
      (by rw [lens.1]; omega) (by rw [lens.2.1]; omega)
    rcases hw with ⟨h, hm, -⟩ | hR
    · exact absurd (by simpa using hm) (hx h)
    · have P0 := part_C1p n W m a b c hD hB r s e 0 hr hs he (by norm_num) hR
      have P1 := part_C1p n W m a b c hD hB r s e 1 hr hs he (by norm_num) hR
      have P2 := part_C1p n W m a b c hD hB r s e 2 hr hs he (by norm_num) hR
      have := C1p_comb n W m 1 1 zero_le_one zero_le_one _ _ _ _ _ _
        (C1p_comb n W m 1 1 zero_le_one zero_le_one _ _ _ _ _ _ P0 P1) P2
      rw [e1, e2, e3]; simpa using this
  · have hc := List.all_eq_true.1 hall _ hm
    simp only [excOK, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with hc | hc
    · omega
    · have := memU_C1p n W m a b c hD chkU (fun e he => chkU_sound e he a b c W hD) _ _ hc hB
      obtain ⟨ds, de⟩ := divmod33 s e he
      simp only [ds, de, evR_utT] at this
      norm_num at this; exact this

/-! ### the theorem -/

/-- **Proposition S91, (C1)**: for T = m + 4 ≥ 4 and W ≥ W*, the U term of every word of the class that rises at
L - 2 is ≥ 0 for every tail outside the exceptional list of its rise, and for every exceptional tail with h > 0
when the checks `excAllR` of its rise hold -/
theorem S91_U (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent)
    (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m)
    (r s e : Nat) (hr : r < 144) (hs : s < 28) (he : e < 33)
    (hx : (∀ h, (33 * s + e, h) ∉ S91UData.excH.getD r []) ∨
      ∃ h, 0 < h ∧ (33 * s + e, h) ∈ S91UData.excH.getD r [] ∧ excAllR r = true) :
    0 ≤ Ut (pre n W F ws) (fun x => tailR r s e x (n (ws.length + 1)) (n (ws.length + 2)) (n (ws.length + 3)) W) := by
  obtain ⟨h1, -, -, h4, -⟩ := S89_all n m hn W hW
  have ha : 1 ≤ n (m + 1) := hn _
  have hb : 1 ≤ n (m + 2) := hn _
  have hc : 1 ≤ n (m + 3) := hn _
  have hP := PiT_pos n hn m
  have hD : Dom (n (m + 1)) (n (m + 2)) (n (m + 3)) W := ⟨ha, hb, hc, by nlinarith⟩
  have hWP : 2 * PiT n m - 3 ≤ W := by
    have : 6 ≤ Ka (n (m + 1)) (n (m + 2)) (n (m + 3)) := by
      unfold Ka; nlinarith [mul_le_mul hb (by linarith : (3 : ℝ) ≤ n (m + 3) + 2) (by norm_num) (by linarith)]
    have hreg : Ka (n (m + 1)) (n (m + 2)) (n (m + 3)) * PiT n m + n (m + 2) * n (m + 3) ≤ W + 1 := by
      unfold Ka; linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n (m + 2)) (by linarith : (0 : ℝ) ≤ n (m + 3))]
  have hC := tail_C1p n W m _ _ _ hD (fun i => base_C1p n hn m W hW i) r s e hr hs he hx
  subst hlen
  rcases S82_U n hn W F hF ws hws hWP
      (fun x => tailR r s e x (n (ws.length + 1)) (n (ws.length + 2)) (n (ws.length + 3)) W) with
    ⟨-, -, -, hy, hU⟩ | ⟨-, hU⟩
  · rw [hU]
    have := hC _ hy
    exact this
  · rw [hU]

/-- **the class that rises at L - 2**: the value is ≥ 0 for every tail outside the exceptional lists, and for every
exceptional tail that is not coupled when `excAllR` holds -/
theorem S91_class (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent)
    (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m)
    (r s e : Nat) (hr : r < 144) (hs : s < 28) (he : e < 33)
    (hx : (∀ h, (33 * s + e, h) ∉ S91UData.excH.getD r []) ∨
      ∃ h, 0 < h ∧ (33 * s + e, h) ∈ S91UData.excH.getD r [] ∧ excAllR r = true) :
    0 ≤ classVal2 n W F ws r s e := by
  rw [classVal2_split]
  have hU := S91_U n hn m W hW F hF ws hws hlen r s e hr hs he hx
  obtain ⟨hK, hP⟩ := S91_KP n hn m W hW F hF ws hws hlen r s e hr hs he
  linarith

end EL.S91
