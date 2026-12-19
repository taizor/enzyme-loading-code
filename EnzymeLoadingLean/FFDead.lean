/-
  Phase 13 (first family, step 1): the dead words and their chain bound (v2.31 FIRSTFAM.md, FF-CLASS, FF-DOM).

  * `Hd`: the ratios reachable by dead prefixes: H_d,0 = three dead first points (0, 0), (n₀, −n₀), (−n₀, n₀);
    H_d,t+1 = C0 letters (maps 0, 1, 2, 3, 5, 6, 7) on H_d,t  ∪  X / uT letters (maps 27..30, 32..34) on H_t.
  * `pre_class`: for a single-variable prefix with f = 1, the ratio lies in H_t, and if the K and P triples are not
    entered (π₄ = π₇ = 0) it lies in H_d,t (the hints of `EL.PrefixKP` give each letter's map and shape).
  * `dead_le`: for opposite signs, ⟨u, y⟩ ≤ B_t(u) on H_d,t, where B_0 = max over the dead points and
    B_{t+1}(u) = max(NC_d(u), (n + 1) B_t(−u) + n EL.Chain.negPart(u)), NC_d the largest X / uT contribution (with the full h_t).
    The C0 letters of ratio −1 are dominated by the carriers (B_t(−u) ≥ |u₁| + |u₂|), those of ratio n − 1 by the X
    letters of ratio n with the same offset (0 ≤ ⟨u, y⟩ ≤ h_t(u) on H_d,t ⊆ H_t).
  * `dead_stop`, `CstD_closed`: the unfolding to a stop tier and its closed form, as `EL.Chain`.
-/
import EnzymeLoadingLean.VxM0

namespace EL.FF
open EL EL.S88 EL.Deriv EL.Letters EL.KPStep EL.Support EL.S64 EL.PrefixKP EL.Chain Finset

def c0L : List Nat := [0, 1, 2, 3, 5, 6, 7]
def xL : List Nat := [27, 28, 29, 30, 32, 33, 34]
def isC0 (i : Fin 37) : Bool := c0L.contains i.val
def isX (i : Fin 37) : Bool := xL.contains i.val

/-- the dead reachable sets -/
noncomputable def Hd (n : ℕ → ℝ) : ℕ → Finset Row
  | 0 => {EL.Vx.ptR 0 (n 0), EL.Vx.ptR 1 (n 0), EL.Vx.ptR 2 (n 0)}
  | t + 1 => (univ.filter (fun i => isC0 i = true)).biUnion (fun i => (Hd n t).image (letAff (L i) (n (t + 1))).app) ∪
      (univ.filter (fun i => isX i = true)).biUnion (fun i => (Ht n t).image (letAff (L i) (n (t + 1))).app)

theorem ptR_H0 (n0 : ℝ) (k : ℕ) (hk : k < 9) : EL.Vx.ptR k n0 ∈ H0 n0 := by
  interval_cases k <;> simp [EL.Vx.ptR, EL.Vx.h0pts, H0] <;> ring_nf <;> simp

theorem Hd_sub (n : ℕ → ℝ) : ∀ t, Hd n t ⊆ Ht n t
  | 0 => by
    intro v hv
    simp only [Hd, mem_insert, mem_singleton] at hv
    rw [Ht_zero]
    rcases hv with rfl | rfl | rfl <;> exact ptR_H0 _ _ (by norm_num)
  | t + 1 => by
    intro v hv
    simp only [Hd, mem_union, mem_biUnion, mem_filter, mem_univ, true_and, mem_image] at hv
    simp only [Ht, mem_biUnion, mem_univ, true_and, mem_image]
    rcases hv with ⟨i, -, w, hw, rfl⟩ | ⟨i, -, w, hw, rfl⟩
    · exact ⟨i, w, Hd_sub n t hw, rfl⟩
    · exact ⟨i, w, hw, rfl⟩

/-- the action of a letter on a ratio -/
theorem ip_app_let (l : LData) (x : ℝ) (u v : Row) :
    ip u ((letAff l x).app v) = gR l x * ip u v + ip u (vR l x) := by
  simp [letAff, scal, Aff.app, ip, vR]; ring

/-! ### the prefix classification -/

set_option maxRecDepth 20000 in
theorem hint_shapes : (List.range 728).all (fun i => match midHint.lookup i with
    | some q => (q.2 != 0 || c0L.contains q.1) && (q.2 != 3 || xL.contains q.1)
    | none => true) = true := by decide +kernel

theorem first_dead : (List.range 79).all (fun i => (firstHint.getD i (9, 9)).1 != 0 ||
    decide ((firstHint.getD i (9, 9)).2 < 3)) = true := by decide +kernel

theorem pt_eval_dead (n0 W : ℝ) (k : ℕ) (hk : k < 3) :
    (Poly.eval (xs n0 W) (pt k).1, Poly.eval (xs n0 W) (pt k).2) = EL.Vx.ptR k n0 := by
  interval_cases k <;> simp [pt, ptsP, EL.Vx.ptR, EL.Vx.h0pts, eval_aff]

theorem pt_mem (k : ℕ) (hk : k < 9) : pt k ∈ ptsP := by
  unfold pt; rw [List.getD_eq_getElem _ _ (by simp [ptsP]; omega)]; exact List.getElem_mem _

theorem dOf_L (i : ℕ) (hi : i < 37) : dOf i = L ⟨i, hi⟩ := EL.Vx.letOf_L ⟨i, hi⟩

/-- **the prefix classification** (FF-CLASS): f = 1 gives a ratio in H_t, and in H_d,t when K and P are not entered -/
theorem pre_class (n : ℕ → ℝ) (W : ℝ) (F : Ent) (hF : F ∈ TierDB.firstL) :
    ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) → pre n W F ws 1 = 1 →
      (pre n W F ws 2, pre n W F ws 3) ∈ Ht n ws.length ∧
      (pre n W F ws 4 = 0 → pre n W F ws 7 = 0 → (pre n W F ws 2, pre n W F ws 3) ∈ Hd n ws.length)
  | [], _, h1 => by
    obtain ⟨i, hi, rfl⟩ := mem_getD _ F hF
    have hfa := first_all
    rw [hfa.2.1] at hi
    have h1' := List.all_eq_true.1 hfa.1 i (List.mem_range.2 hi)
    simp only [firstOK1, Bool.and_eq_true, decide_eq_true_eq] at h1'
    obtain ⟨⟨hs, hp⟩, hrow⟩ := h1'
    have hd := List.all_eq_true.1 first_dead i (List.mem_range.2 hi)
    have hv : ∀ y, 1 ≤ y → y ≤ 9 → pre n W (TierDB.firstL.getD i []) [] y =
        Poly.eval (xs (n 0) W) (flook (fspec (pt (firstHint.getD i (9, 9)).2).1 (pt (firstHint.getD i (9, 9)).2).2
          (firstHint.getD i (9, 9)).1) y) := by
      intro y h1 h9
      simp only [pre, show lev1 y = true by simp [lev1]; omega, if_true]
      exact row_sound _ _ hrow _ _ y h1 h9
    generalize hq : firstHint.getD i (9, 9) = q at hv hs hp hd
    obtain ⟨s, pi⟩ := q
    simp only at hv hs hp hd
    have hH : (Poly.eval (xs (n 0) W) (pt pi).1, Poly.eval (xs (n 0) W) (pt pi).2) ∈ Ht n 0 := by
      rw [Ht_zero]; exact ptsP_H0 (n 0) W _ (pt_mem pi hp)
    rw [hv 1 le_rfl (by norm_num)] at h1
    simp only [List.length_nil]
    rw [hv 2 (by norm_num) (by norm_num), hv 3 (by norm_num) (by norm_num), hv 4 (by norm_num) (by norm_num),
      hv 7 (by norm_num) (by norm_num)]
    interval_cases s
    · have hpi : pi < 3 := by simpa using hd
      refine ⟨by simpa [flook, fspec] using hH, fun _ _ => ?_⟩
      have e2 : flook (fspec (pt pi).1 (pt pi).2 0) 2 = (pt pi).1 := by simp [flook, fspec]
      have e3 : flook (fspec (pt pi).1 (pt pi).2 0) 3 = (pt pi).2 := by simp [flook, fspec]
      rw [e2, e3, pt_eval_dead (n 0) W pi hpi]
      interval_cases pi <;> simp [Hd]
    · refine ⟨by simpa [flook, fspec] using hH, fun h4 _ => ?_⟩
      simp [flook, fspec, eval_cst] at h4
    · refine ⟨by simpa [flook, fspec] using hH, fun _ h7 => ?_⟩
      simp [flook, fspec, eval_cst] at h7
    all_goals (exfalso; simp [flook, fspec, Poly.eval] at h1)
  | M :: ws, hws, h1 => by
    set t := ws.length with htdef
    have hlen : (M :: ws).length = t + 1 := by simp [htdef]
    rw [hlen]
    obtain ⟨i, hi, rfl⟩ := mem_getD _ M (hws M List.mem_cons_self)
    rw [midL_len] at hi
    have h1' := List.all_eq_true.1 mid_all i (List.mem_range.2 hi)
    have hsh := List.all_eq_true.1 hint_shapes i (List.mem_range.2 hi)
    unfold midOK1 at h1'
    generalize hq : midHint.lookup i = q at h1' hsh
    cases q with
    | none =>
      exfalso
      have hz : pre n W F (TierDB.midL.getD i [] :: ws) 1 = 0 := by
        rw [pre_cons n W F _ ws (fun _ _ => 0) (fun x y' _ _ _ _ => ev_zero_lev11 _ h1' _ _ _ _ (by simp [lev1]; omega)
          (by simp [lev1]; omega)) 1 le_rfl (by norm_num)]
        simp [nxt]
      rw [hz] at h1; norm_num at h1
    | some q =>
      obtain ⟨di, s⟩ := q
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1' hsh
      obtain ⟨⟨⟨⟨⟨hdi, hs⟩, hdm⟩, hbl⟩, -⟩, -⟩ := h1'
      obtain ⟨hs0, hs3⟩ := hsh
      set d := dOf di
      have hE := fun x y h1 h2 h3 h4 => ev_Emat _ d s hdm hbl (n (t + 1)) W x y h1 h2 h3 h4
      have hcol : ∀ y, 1 ≤ y → y ≤ 9 → pre n W F (TierDB.midL.getD i [] :: ws) y =
          nxt (Emat d s (n (t + 1)) W) (pre n W F ws) y := pre_cons n W F _ ws _ hE
      obtain ⟨u1, u2, u3⟩ := nxt_U d s (n (t + 1)) W (pre n W F ws) hs
      rw [← hcol 1 le_rfl (by norm_num)] at u1; rw [← hcol 2 (by norm_num) (by norm_num)] at u2
      rw [← hcol 3 (by norm_num) (by norm_num)] at u3
      have hf1 : pre n W F ws 1 = 1 := by rw [← u1]; exact h1
      obtain ⟨ih1, ih2⟩ := pre_class n W F hF ws (fun M' h => hws M' (List.mem_cons_of_mem _ h)) hf1
      have happ : (pre n W F (TierDB.midL.getD i [] :: ws) 2, pre n W F (TierDB.midL.getD i [] :: ws) 3) =
          (letAff (L ⟨di, hdi⟩) (n (t + 1))).app (pre n W F ws 2, pre n W F ws 3) := by
        rw [u2, u3, hf1, ← dOf_L di hdi]
        simp [letAff, scal, Aff.app]; constructor <;> ring
      have hH : (pre n W F (TierDB.midL.getD i [] :: ws) 2, pre n W F (TierDB.midL.getD i [] :: ws) 3) ∈
          Ht n (t + 1) := by
        rw [happ]; simp only [Ht, mem_biUnion, mem_univ, true_and, mem_image]
        exact ⟨⟨di, hdi⟩, _, ih1, rfl⟩
      refine ⟨hH, fun h4 h7 => ?_⟩
      have h4' : pre n W F (TierDB.midL.getD i [] :: ws) 4 = (kT (nxt (Emat d s (n (t + 1)) W) (pre n W F ws))).1 := by
        rw [hcol 4 (by norm_num) (by norm_num)]; rfl
      have h7' : pre n W F (TierDB.midL.getD i [] :: ws) 7 = (pT (nxt (Emat d s (n (t + 1)) W) (pre n W F ws))).1 := by
        rw [hcol 7 (by norm_num) (by norm_num)]; rfl
      rw [happ]
      simp only [Hd, mem_union, mem_biUnion, mem_filter, mem_univ, true_and, mem_image]
      interval_cases s
      · -- C0: K and P carried
        obtain ⟨k0, p0⟩ := nxt_C0 d (n (t + 1)) W (pre n W F ws)
        rw [k0] at h4'; rw [p0] at h7'
        simp only [step, kT, pT] at h4' h7'
        have hk4 : pre n W F ws 4 = 0 := by linarith
        have hk7 : pre n W F ws 7 = 0 := by linarith
        left
        exact ⟨⟨di, hdi⟩, by simpa [isC0] using hs0.resolve_left (by simp), _, ih2 hk4 hk7, rfl⟩
      · obtain ⟨k0, -⟩ := nxt_C1 d (n (t + 1)) W (pre n W F ws)
        rw [k0] at h4'; rw [h4', hf1] at h4; norm_num at h4
      · obtain ⟨-, p0⟩ := nxt_FC d (n (t + 1)) W (pre n W F ws)
        rw [p0] at h7'; rw [h7', hf1] at h7; norm_num at h7
      · right
        exact ⟨⟨di, hdi⟩, by simpa [isX] using hs3.resolve_left (by simp), _, ih1, rfl⟩

/-! ### the dead chain bound -/

theorem isX27 : isX ⟨27, by norm_num⟩ = true := by decide

noncomputable def NCd (n : ℕ → ℝ) (t : ℕ) (u : Row) : ℝ :=
  (univ.filter (fun i : Fin 37 => isX i = true)).sup' ⟨⟨27, by norm_num⟩, mem_filter.2 ⟨mem_univ _, isX27⟩⟩
    (fun i => K n t i u)

noncomputable def h0d (n0 : ℝ) (u : Row) : ℝ :=
  max (max (ip u (EL.Vx.ptR 0 n0)) (ip u (EL.Vx.ptR 1 n0))) (ip u (EL.Vx.ptR 2 n0))

noncomputable def Bd (n : ℕ → ℝ) : ℕ → Row → ℝ
  | 0, u => h0d (n 0) u
  | t + 1, u => max (NCd n t u) ((n (t + 1) + 1) * Bd n t (-u) + n (t + 1) * EL.Chain.negPart u)

theorem K_le_NCd (n : ℕ → ℝ) (t : ℕ) (i : Fin 37) (hi : isX i = true) (u : Row) : K n t i u ≤ NCd n t u :=
  le_sup' (fun i => K n t i u) (by simp [hi])

theorem K_of_g0 (n : ℕ → ℝ) (t : ℕ) (i : Fin 37) (hg : (L i).gc = 0 ∧ (L i).gn = 0) (u : Row) :
    K n t i u = ip u (vR (L i) (n (t + 1))) := by
  simp [K, gR, hg.1, hg.2]

theorem opp_abs (v : Row) (h : Opp v) : |v.1| + |v.2| = |v.1 - v.2| := by
  unfold Opp at h
  rcases le_total 0 v.1 with h1 | h1 <;> rcases le_total 0 v.2 with h2 | h2
  · have hz : v.1 * v.2 = 0 := le_antisymm h (mul_nonneg h1 h2)
    rcases mul_eq_zero.1 hz with e | e <;> rw [e] <;> simp [abs_neg]
  · rw [abs_of_nonneg h1, abs_of_nonpos h2, abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos h1, abs_of_nonneg h2, abs_of_nonpos (by linarith)]; ring
  · have hz : v.1 * v.2 = 0 := le_antisymm h (by nlinarith)
    rcases mul_eq_zero.1 hz with e | e <;> rw [e] <;> simp [abs_neg]

/-- the dead bound dominates |u₁| + |u₂| on opposite signs (constant X letters, dead first points) -/
theorem Bd_lower (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : ∀ t (v : Row), Opp v → |v.1| + |v.2| ≤ Bd n t v
  | 0, v, hv => by
    rw [opp_abs v hv]
    simp only [Bd, h0d]
    have h1 : ip v (EL.Vx.ptR 1 (n 0)) = n 0 * (v.1 - v.2) := by simp [ip, EL.Vx.ptR, EL.Vx.h0pts]; ring
    have h2 : ip v (EL.Vx.ptR 2 (n 0)) = n 0 * (v.2 - v.1) := by simp [ip, EL.Vx.ptR, EL.Vx.h0pts]; ring
    rw [h1, h2]
    have := hn 0
    rcases le_total 0 (v.1 - v.2) with h | h
    · rw [abs_of_nonneg h]; refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_right _ _); nlinarith
    · rw [abs_of_nonpos h]; refine le_trans ?_ (le_max_right _ _); nlinarith
  | t + 1, v, hv => by
    rw [opp_abs v hv]
    simp only [Bd]
    refine le_trans ?_ (le_max_left _ _)
    have k28 := K_le_NCd n t ⟨28, by norm_num⟩ (by decide) v
    have k30 := K_le_NCd n t ⟨30, by norm_num⟩ (by decide) v
    rw [K_of_g0 n t _ (by decide)] at k28 k30
    have e28 : ip v (vR (L ⟨28, by norm_num⟩) (n (t + 1))) = n (t + 1) * (v.2 - v.1) := by
      simp [ip, vR, L, letterData]; ring
    have e30 : ip v (vR (L ⟨30, by norm_num⟩) (n (t + 1))) = n (t + 1) * (v.1 - v.2) := by
      simp [ip, vR, L, letterData]; ring
    rw [e28] at k28; rw [e30] at k30
    have := hn (t + 1)
    rcases le_total 0 (v.1 - v.2) with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith

theorem hT_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : ∀ t (u : Row), 0 ≤ hT n t u
  | 0, u => hT0_nonneg n hn u
  | t + 1, u => by
    have := K_le n t ⟨27, by norm_num⟩ u
    rw [K_of_g0 n t _ (by decide)] at this
    have e : ip u (vR (L ⟨27, by norm_num⟩) (n (t + 1))) = 0 := by simp [ip, vR, L, letterData]
    linarith

/-- a letter on a ratio of H_t: at most the letter's contribution -/
theorem app_le_K (n : ℕ → ℝ) (t : ℕ) (i : Fin 37) (u v : Row) (hv : v ∈ Ht n t) :
    ip u ((letAff (L i) (n (t + 1))).app v) ≤ K n t i u := by
  rw [ip_app_let]; unfold K
  by_cases hg : 0 ≤ gR (L i) (n (t + 1))
  · rw [if_pos hg, abs_of_nonneg hg]
    have := le_h (Ht n t) (Ht_ne n t) u v hv
    have := mul_le_mul_of_nonneg_left this hg
    unfold hT; linarith
  · rw [if_neg hg, abs_of_neg (not_le.1 hg)]
    have := le_h (Ht n t) (Ht_ne n t) (-u) v hv
    have h2 : ip (-u) v = - ip u v := by simp [ip]; ring
    rw [h2] at this
    have := mul_le_mul_of_nonneg_left this (le_of_lt (neg_pos.2 (not_le.1 hg)))
    unfold hT; nlinarith

theorem c0_cases (i : Fin 37) (h : isC0 i = true) :
    (L i = ⟨-1, 0, 0, 0, 0, 0⟩ ∨ L i = ⟨-1, 0, 0, -1, 0, 1⟩ ∨ L i = ⟨-1, 0, 0, 1, 0, -1⟩) ∨
    (i.val = 2 ∨ i.val = 5) ∨ isCarrier i = true := by
  revert i; decide

/-- **the dead chain bound** (FF-DOM) -/
theorem dead_le (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : ∀ t, ∀ y ∈ Hd n t, ∀ u : Row, Opp u → ip u y ≤ Bd n t u
  | 0, y, hy, u, _ => by
    simp only [Hd, mem_insert, mem_singleton] at hy
    simp only [Bd, h0d]
    rcases hy with rfl | rfl | rfl
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  | t + 1, y, hy, u, hu => by
    simp only [Hd, mem_union, mem_biUnion, mem_filter, mem_univ, true_and, mem_image] at hy
    have hnt := hn (t + 1)
    rcases hy with ⟨i, hi, w, hw, rfl⟩ | ⟨i, hi, w, hw, rfl⟩
    · rw [ip_app_let]
      have hneg : 0 ≤ EL.Chain.negPart u := by
        unfold EL.Chain.negPart; by_contra hc; push_neg at hc
        have h1 := lt_of_le_of_lt (le_max_left _ _) hc
        have h2 := lt_of_le_of_lt (le_max_right _ _) hc
        unfold Opp at hu; nlinarith
      have ihn := dead_le n hn t w hw (-u) (opp_neg u hu)
      have hlow := Bd_lower n hn t (-u) (opp_neg u hu)
      have hipn : ip (-u) w = - ip u w := by simp [ip]; ring
      rcases c0_cases i hi with hm1 | h25 | hcar
      · -- ratio −1: dominated by a carrier
        have hg : gR (L i) (n (t + 1)) = -1 := by rcases hm1 with h | h | h <;> simp [gR, h]
        have hoff : ip u (vR (L i) (n (t + 1))) ≤ n (t + 1) * (|u.1| + |u.2|) := by
          have a1 := neg_abs_le u.1; have a2 := le_abs_self u.1
          have b1 := neg_abs_le u.2; have b2 := le_abs_self u.2
          rcases hm1 with h | h | h <;> simp [ip, vR, h] <;> nlinarith
        simp only [Bd]
        refine le_trans ?_ (le_max_right _ _)
        rw [hg]
        have : |(-u).1| + |(-u).2| = |u.1| + |u.2| := by simp
        rw [this] at hlow
        have hm := mul_le_mul_of_nonneg_left hlow (by linarith : (0:ℝ) ≤ n (t + 1))
        nlinarith
      · -- ratio n − 1: dominated by the X letter of ratio n with the same offset
        have hwH : ip u w ≤ hT n t u := le_h (Ht n t) (Ht_ne n t) u w (Hd_sub n t hw)
        have h0 := hT_nonneg n hn t u
        have hmul := mul_le_mul_of_nonneg_left hwH (by linarith : (0:ℝ) ≤ n (t + 1) - 1)
        rcases h25 with h2 | h5
        · have hi2 : i = ⟨2, by norm_num⟩ := Fin.ext h2
          subst hi2
          have hK := K_le_NCd n t ⟨29, by norm_num⟩ (by decide) u
          simp only [K, gR, vR, L, letterData] at hK ⊢
          norm_num at hK ⊢
          rw [if_pos (by linarith), abs_of_nonneg (by linarith)] at hK
          simp only [Bd]
          refine le_trans ?_ (le_max_left _ _)
          simp [ip] at hK hmul ⊢
          nlinarith
        · have hi5 : i = ⟨5, by norm_num⟩ := Fin.ext h5
          subst hi5
          have hK := K_le_NCd n t ⟨32, by norm_num⟩ (by decide) u
          simp only [K, gR, vR, L, letterData] at hK ⊢
          norm_num at hK ⊢
          rw [if_pos (by linarith), abs_of_nonneg (by linarith)] at hK
          simp only [Bd]
          refine le_trans ?_ (le_max_left _ _)
          simp [ip] at hK hmul ⊢
          nlinarith
      · -- carriers 6, 7
        have hc : i ∈ univ.filter (fun i : Fin 37 => isCarrier i = true) := by simp [hcar]
        rw [carriers] at hc
        simp only [mem_insert, mem_singleton] at hc
        simp only [Bd]
        refine le_trans ?_ (le_max_right _ _)
        rcases hc with rfl | rfl
        · simp only [carrier_data.1, gR, vR, ip, EL.Chain.negPart]
          push_cast
          have := le_max_right (-u.1) (-u.2)
          simp only [ip] at ihn hipn; nlinarith
        · simp only [carrier_data.2, gR, vR, ip, EL.Chain.negPart]
          push_cast
          have := le_max_left (-u.1) (-u.2)
          simp only [ip] at ihn hipn; nlinarith
    · simp only [Bd]
      exact le_trans (app_le_K n t i u w hw) (le_trans (K_le_NCd n t i hi u) (le_max_left _ _))

/-- the dead value carried from the stop tier -/
noncomputable def CstD (n : ℕ → ℝ) (τ : ℕ) : ℕ → Row → ℝ
  | s, u => if s ≤ τ then (if τ = 0 then h0d (n 0) u else NCd n (τ - 1) u) else
      (n s + 1) * CstD n τ (s - 1) (-u) + n s * EL.Chain.negPart u
termination_by s => s
decreasing_by omega

theorem CstD_self (n : ℕ → ℝ) (τ : ℕ) (u : Row) :
    CstD n τ τ u = if τ = 0 then h0d (n 0) u else NCd n (τ - 1) u := by
  rw [CstD]; simp

theorem CstD_succ (n : ℕ → ℝ) (τ s : ℕ) (h : τ ≤ s) (u : Row) :
    CstD n τ (s + 1) u = (n (s + 1) + 1) * CstD n τ s (-u) + n (s + 1) * EL.Chain.negPart u := by
  rw [CstD]; simp [show ¬ (s + 1 ≤ τ) by omega]

theorem dead_stop (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : ∀ t (u : Row), ∃ τ ≤ t, Bd n t u ≤ CstD n τ t u
  | 0, u => ⟨0, le_rfl, by rw [CstD_self]; simp [Bd]⟩
  | t + 1, u => by
    by_cases hm : NCd n t u ≤ (n (t + 1) + 1) * Bd n t (-u) + n (t + 1) * EL.Chain.negPart u
    · obtain ⟨τ, hτ, hb⟩ := dead_stop n hn t (-u)
      refine ⟨τ, by omega, ?_⟩
      rw [Bd, max_eq_right hm, CstD_succ n τ t hτ]
      have h3 : 0 ≤ n (t + 1) + 1 := by linarith [hn (t + 1)]
      nlinarith
    · refine ⟨t + 1, le_rfl, ?_⟩
      rw [Bd, max_eq_left (le_of_lt (not_le.1 hm)), CstD_self]; simp

theorem CstD_closed (n : ℕ → ℝ) (τ : ℕ) : ∀ t (u : Row), τ ≤ t →
    CstD n τ t u = (seg n τ t).1 * CstD n τ τ (flipPow (t - τ) u) + EL.Chain.negPart u * (seg n τ t).2.1 +
      EL.Chain.posPart u * (seg n τ t).2.2
  | t, u, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [seg_self]; simp [flipPow]
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [CstD_succ n τ t' (by omega), CstD_closed n τ t' (-u) (by omega), seg_succ n τ t' (by omega)]
      have hf : flipPow (t' - τ) (-u) = flipPow (t' + 1 - τ) u := by
        unfold flipPow
        rw [show t' + 1 - τ = (t' - τ) + 1 by omega]
        split_ifs with h1 h2 h2 <;> first | omega | simp
      rw [hf, negPart_neg, show EL.Chain.posPart (-u) = EL.Chain.negPart u by simp [EL.Chain.negPart, EL.Chain.posPart]]
      simp only; ring

end EL.FF
