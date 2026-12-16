/-
  Phase 10 (E, continued): the class value on stored letters, the vanishing classes, and the transfer of S88 to
  letters in the generator cones.
-/
import EnzymeLoadingLean.GenRed
import EnzymeLoadingLean.LetterGen

namespace EL.GenRed
open EL EL.S88 EL.Deriv EL.Cone EL.PrefixKP EL.Tails EL.TailCov EL.S82 EL.Path EL.S88Asm EL.Words

/-! ### finite sums over the 20 states -/

theorem sumFin_lev1 (f : ℕ → ℝ) :
    (∑ x : Fin 20, if lev1 x.val then f x.val else 0) = ((List.range' 1 9).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if lev1 i then f i else 0)]
  simp [Finset.sum_range_succ, lev1, List.range']
  ring

theorem sumFin_l2 (f : ℕ → ℝ) :
    (∑ x : Fin 20, if l2 x.val then f x.val else 0) = (lev2.map f).sum := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if l2 i then f i else 0)]
  simp [Finset.sum_range_succ, l2, lev2]
  ring

/-! ### the stored middle letters in tier order -/

/-- the matrices of the stored middle letters, `ws` listed from the last tier back as in `pre` -/
noncomputable def midMats (n : ℕ → ℝ) (W : ℝ) : List Ent → List Mt
  | [] => []
  | M :: ws => midMats n W ws ++ [mat M (n (ws.length + 1)) W]

theorem row_eq (n : ℕ → ℝ) (W : ℝ) (F : Ent) : ∀ (ws : List Ent) (y : Fin 20),
    (P11 (mat F (n 0) W) * ((midMats n W ws).map P11).prod) 1 y = pre n W F ws y.val
  | [], y => by
    simp only [midMats, List.map_nil, List.prod_nil, Matrix.mul_one, P11, mat, pre]
    by_cases h : lev1 y.val <;> simp [h, lev1]
  | M :: ws, y => by
    simp only [midMats, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    simp only [row_eq n W F ws, pre]
    by_cases hy : lev1 y.val
    · rw [if_pos hy, ← sumFin_lev1]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [P11, mat, hy, Bool.and_true]
      split_ifs <;> simp
    · rw [if_neg hy]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      simp [P11, hy]

/-- on stored letters the class value of the matrices is the class value of S82 -/
theorem classValM_eq (n : ℕ → ℝ) (W : ℝ) (F : Ent) (ws : List Ent) (i j : Nat) :
    classValM (mat F (n 0) W) (midMats n W ws) (mat (letterOf 1 i) (n (ws.length + 1)) W)
      (mat (letterOf 2 j) (n (ws.length + 2)) W) = classVal n W F ws i j := by
  unfold classValM classVal
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [row_eq n W F ws]
  have hpre : ∀ x : ℕ, ¬ lev1 x → pre n W F ws x = 0 := by
    intro x hx; cases ws <;> simp [pre, hx]
  rw [← sumFin_lev1]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : lev1 x.val
  · rw [if_pos hx, Matrix.mul_apply, Finset.mul_sum, ← sumFin_l2]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases hm : l2 m.val
    · simp [P12, P2E, mat, hx, hm]; ring
    · simp [P12, P2E, hm]
  · rw [if_neg hx, hpre _ hx, zero_mul]

/-! ### vanishing classes -/

theorem lev_vals : (List.range' 1 9).all (fun x => levN x == 1) = true ∧ lev2.all (fun m => levN m == 2) = true := by
  decide +kernel

theorem rise_zero (n : ℕ → ℝ) (W : ℝ) (F : Ent) (ws : List Ent) (i j : Nat) (hi : i ∈ ConeData.midGens)
    (hr : isRise i = false) : classVal n W F ws i j = 0 := by
  have hno : ∀ e ∈ letterOf 1 i, ¬ (levN e.1 = 1 ∧ levN e.2.1 = 2) := by
    intro e he hc
    have : isRise i = true := by
      unfold isRise
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq]
      exact ⟨by simpa using hi, e, he, hc⟩
    simp [hr] at this
  unfold classVal
  refine List.sum_eq_zero (fun a ha => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  refine List.sum_eq_zero (fun b hb => ?_)
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
  have hx1 : levN x = 1 := by have := List.all_eq_true.1 lev_vals.1 x hx; simpa using this
  have hm2 : levN m = 2 := by have := List.all_eq_true.1 lev_vals.2 m hm; simpa using this
  rw [ev_zero_of _ _ _ x m (fun e he h1 h2 => absurd ⟨h1 ▸ hx1, h2 ▸ hm2⟩ (hno e he))]
  ring

theorem last_zero (n : ℕ → ℝ) (W : ℝ) (F : Ent) (ws : List Ent) (i j : Nat) (hj : j ∈ ConeData.lastGens)
    (he : isLastCol j = false) : classVal n W F ws i j = 0 := by
  have hno : ∀ e ∈ letterOf 2 j, ¬ (levN e.1 = 2 ∧ e.2.1 = 19) := by
    intro e he' hc
    have : isLastCol j = true := by
      unfold isLastCol
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq]
      exact ⟨by simpa using hj, e, he', hc⟩
    simp [he] at this
  unfold classVal
  refine List.sum_eq_zero (fun a ha => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  refine List.sum_eq_zero (fun b hb => ?_)
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
  have hm2 : levN m = 2 := by have := List.all_eq_true.1 lev_vals.2 m hm; simpa using this
  rw [ev_zero_of _ _ _ m 19 (fun e he' h1 h2 => absurd ⟨h1 ▸ hm2, h2⟩ (hno e he'))]
  ring

/-! ### generator facts -/

theorem gens_facts : ConeData.firstGens.all (· < TierDB.firstL.length) = true ∧
    ConeData.midGens.all (· < TierDB.midL.length) = true ∧ ConeData.midGens.all (· < 728) = true ∧
    ConeData.lastGens.all (· < 271) = true := by decide +kernel

theorem first_mem (g : Nat) (hg : g ∈ ConeData.firstGens) : letterOf 0 g ∈ TierDB.firstL := by
  have h := List.all_eq_true.1 gens_facts.1 g hg
  simp only [decide_eq_true_eq] at h
  simp only [letterOf, List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem mid_mem (g : Nat) (hg : g ∈ ConeData.midGens) : letterOf 1 g ∈ TierDB.midL := by
  have h := List.all_eq_true.1 gens_facts.2.1 g hg
  simp only [decide_eq_true_eq] at h
  simp only [letterOf, List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem rise_idx (i : Nat) (hi : i ∈ ConeData.midGens) (hr : isRise i = true) : ∃ r < 144, riseL.getD r 0 = i := by
  have h728 : i < 728 := by have := List.all_eq_true.1 gens_facts.2.2.1 i hi; simpa using this
  have hm : i ∈ riseL := by rw [riseL_eq]; simp [List.mem_filter, h728, hr]
  obtain ⟨r, hr', rfl⟩ := List.mem_iff_getElem.1 hm
  exact ⟨r, by simpa [lens.1] using hr', by simp [List.getElem?_eq_getElem hr']⟩

theorem last_idx (j : Nat) (hj : j ∈ ConeData.lastGens) (he : isLastCol j = true) : ∃ e < 33, lastL.getD e 0 = j := by
  have h271 : j < 271 := by have := List.all_eq_true.1 gens_facts.2.2.2 j hj; simpa using this
  have hm : j ∈ lastL := by rw [lastL_eq]; simp [List.mem_filter, h271, he]
  obtain ⟨e, he', rfl⟩ := List.mem_iff_getElem.1 hm
  exact ⟨e, by simpa [lens.2.1] using he', by simp [List.getElem?_eq_getElem he']⟩

/-! ### generator words in tier order -/

/-- the generator set of tier t at size s -/
def GS (t : Nat) (s W : ℝ) : Set Mt := {G | ∃ g ∈ gensOf t, G = mat (letterOf t g) s W}

theorem midMats_range (n : ℕ → ℝ) (W : ℝ) (f : ℕ → Ent) : ∀ L : ℕ,
    midMats n W ((List.range L).reverse.map f) = (List.range L).map (fun k => mat (f k) (n (k + 1)) W)
  | 0 => rfl
  | L + 1 => by
    rw [List.range_succ, List.reverse_append, List.map_append, List.map_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.singleton_append, midMats, midMats_range n W f L, List.length_map, List.length_reverse, List.length_range]

/-- a generator word of the middle tiers is the matrix list of a stored word -/
theorem gen_word (n : ℕ → ℝ) (W : ℝ) (L : ℕ) (A : ℕ → Mt) (gs : List Mt)
    (h : List.Forall₂ (fun g q => g ∈ q.1) gs ((List.range L).map (fun k => (GS 1 (n (k + 1)) W, A k)))) :
    ∃ ws : List Ent, ws.length = L ∧ (∀ M ∈ ws, M ∈ TierDB.midL) ∧ midMats n W ws = gs := by
  have hl := h.length_eq
  simp only [List.length_map, List.length_range] at hl
  have hg : ∀ k (hk : k < L), ∃ g ∈ gensOf 1, gs[k]'(by omega) = mat (letterOf 1 g) (n (k + 1)) W := by
    intro k hk
    have := (List.forall₂_iff_get.1 h).2 k (by omega) (by simp [hk])
    simpa [GS] using this
  classical
  let ch : ℕ → Nat := fun k => if hk : k < L then (hg k hk).choose else 0
  refine ⟨(List.range L).reverse.map (fun k => letterOf 1 (ch k)), by simp, ?_, ?_⟩
  · intro M hM
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hM
    have hk' : k < L := by simpa using hk
    have := (hg k hk').choose_spec.1
    simp only [ch, dif_pos hk']
    exact mid_mem _ (by simpa [gensOf] using this)
  · rw [midMats_range]
    apply List.ext_getElem (by simp [hl])
    intro k h1 h2
    have hk : k < L := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, ch, dif_pos hk]
    exact ((hg k hk).choose_spec.2).symm

/-- **S55-CLASSVAL-CONNECTION / S88-GENERAL-TRANSFER** (conditional on hU, hFF as in `S88_assembly`): for a first
letter, middle letters (tier k + 1 at size n (k + 1)), a rise letter (size n (m + 2)) and a last letter (size n (m + 3)),
each a nonnegative combination of the generators of its tier at its size, the class value is ≥ 0. -/
theorem S88_general (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (hU : ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u)
    (hFF : ∀ F ∈ TierDB.firstL, ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) → ws.length = m + 1 →
      ∀ r < 144, ∀ e < 33, pc r e ≠ 0 → gd TailData.uOfC (pc r e - 1) 0 ≠ 0 →
      gd EL.TailPart.uModeC (gd TailData.uOfC (pc r e - 1) 0 - 1) 9 = 4 →
      0 ≤ classVal n W F ws (riseL.getD r 0) (lastL.getD e 0))
    (F R E : Mt) (A : ℕ → Mt) (hF : InCone (GS 0 (n 0) W) F)
    (hA : ∀ k < m + 1, InCone (GS 1 (n (k + 1)) W) (A k))
    (hR : InCone (GS 1 (n (m + 2)) W) R) (hE : InCone (GS 2 (n (m + 3)) W) E) :
    0 ≤ classValM F ((List.range (m + 1)).map A) R E := by
  have hmap : (List.range (m + 1)).map A =
      ((List.range (m + 1)).map (fun k => (GS 1 (n (k + 1)) W, A k))).map Prod.snd := by simp
  rw [hmap]
  refine classValM_reduce _ _ _ _ F R E hF (fun q hq => ?_) hR hE ?_
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hq
    exact hA k (by simpa using hk)
  · intro G0 hG0 gs hgs GR hGR GE hGE
    obtain ⟨g0, hg0, rfl⟩ := hG0
    obtain ⟨i, hi, rfl⟩ := hGR
    obtain ⟨j, hj, rfl⟩ := hGE
    obtain ⟨ws, hlen, hws, rfl⟩ := gen_word n W (m + 1) A gs hgs
    have e1 : m + 2 = ws.length + 1 := by omega
    have e2 : m + 3 = ws.length + 2 := by omega
    rw [e1, e2, classValM_eq]
    have hi' : i ∈ ConeData.midGens := by simpa [gensOf] using hi
    have hj' : j ∈ ConeData.lastGens := by simpa [gensOf] using hj
    have hF0 := first_mem g0 (by simpa [gensOf] using hg0)
    cases hr : isRise i
    · rw [rise_zero n W _ ws i j hi' hr]
    cases he : isLastCol j
    · rw [last_zero n W _ ws i j hj' he]
    obtain ⟨r, hr144, rfl⟩ := rise_idx i hi' hr
    obtain ⟨e, he33, rfl⟩ := last_idx j hj' he
    exact S88_assembly n hn m W hW _ hF0 ws hws hlen hU (fun r' hr' e' he' h1 h2 h3 =>
      hFF _ hF0 ws hws hlen r' hr' e' he' h1 h2 h3) r hr144 e he33

/-- a letter at actual positions of tier t and integer size s satisfying the hypotheses of `LetterAt.inCone` -/
def LetterOK (W : ℝ) (t s : ℕ) (q : EL.TierLink.LetterAt) : Prop :=
  q.t = t ∧ q.n = s ∧ q.vl ∈ EL.LGen.monomials t ∧ 2 * (s : ℝ) - 1 ≤ W ∧ EL.Hull.Realizable q.n q.P

theorem LetterOK.cone (W : ℝ) (t s : ℕ) (ht : t < 3) (hs : 1 ≤ s) (q : EL.TierLink.LetterAt) (h : LetterOK W t s q) :
    InCone (GS t (s : ℝ) W) (q.realMat W) := by
  obtain ⟨rfl, rfl, h1, h2, h3⟩ := h
  exact q.inCone W ht h1 (by exact_mod_cast hs) h2 h3

/-- **S88-GENERAL-TRANSFER** for letters at actual positions with positive integer sizes N (conditional on hU, hFF) -/
theorem S88_letterAt (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (m : ℕ) (W : ℝ) (hW : WstarT (fun t => (N t : ℝ)) (m + 4) ≤ W)
    (hU : ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U (fun t => (N t : ℝ)) W m u)
    (hFF : ∀ F ∈ TierDB.firstL, ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) → ws.length = m + 1 →
      ∀ r < 144, ∀ e < 33, pc r e ≠ 0 → gd TailData.uOfC (pc r e - 1) 0 ≠ 0 →
      gd EL.TailPart.uModeC (gd TailData.uOfC (pc r e - 1) 0 - 1) 9 = 4 →
      0 ≤ classVal (fun t => (N t : ℝ)) W F ws (riseL.getD r 0) (lastL.getD e 0))
    (qF qR qE : EL.TierLink.LetterAt) (qs : ℕ → EL.TierLink.LetterAt)
    (hF : LetterOK W 0 (N 0) qF) (hA : ∀ k < m + 1, LetterOK W 1 (N (k + 1)) (qs k))
    (hR : LetterOK W 1 (N (m + 2)) qR) (hE : LetterOK W 2 (N (m + 3)) qE) :
    0 ≤ classValM (qF.realMat W) ((List.range (m + 1)).map (fun k => (qs k).realMat W)) (qR.realMat W) (qE.realMat W) :=
  S88_general (fun t => (N t : ℝ)) (fun t => by exact_mod_cast hN t) m W hW hU hFF _ _ _ _
    (hF.cone W 0 _ (by omega) (hN 0)) (fun k hk => (hA k hk).cone W 1 _ (by omega) (hN _))
    (hR.cone W 1 _ (by omega) (hN _)) (hE.cone W 2 _ (by omega) (hN _))

end EL.GenRed
