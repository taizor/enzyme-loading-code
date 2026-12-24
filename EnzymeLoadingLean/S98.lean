/-
  Phase 40: **Theorem S98** (the bounce class): for T = m + 4 ≥ 4 and W ≥ W*, every connected word of a closed or an
  open-start path with at least one bounce (a cut at level 2 followed by a cut at level 1) has value ≥ 0.  The words
  are the words of all stored letters of Proposition S58 (`EL.S58.val`), not only of the cone generators.
-/
import EnzymeLoadingLean.S98Step
import EnzymeLoadingLean.S58

namespace EL.S98
open Finset EL EL.S88 EL.Deriv EL.Cone EL.Words EL.Path EL.S58 EL.S92

/-- a word has a bounce: an internal cut at level 2 followed by an internal cut at level 1 -/
def Bounce (closed : Bool) (T : ℕ) (w : ℕ → ℕ) : Prop :=
  ∃ t, 1 ≤ t ∧ t + 1 < T ∧ lvl closed T w t = 2 ∧ lvl closed T w (t + 1) = 1

section
variable (closed : Bool) (T : ℕ) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ)

/-- the left row at the cut after c tiers and the right column at the same cut -/
noncomputable def lv (c : ℕ) (y : ℕ) : ℝ :=
  if h : y < 20 then prodFrom (tierMat closed T N W w) 0 c (startSt closed) ⟨y, h⟩ else 0
noncomputable def rv (c : ℕ) (x : ℕ) : ℝ :=
  if h : x < 20 then prodFrom (tierMat closed T N W w) c (T - c) ⟨x, h⟩ 19 else 0

theorem lv_succ (c : ℕ) (y : ℕ) (hy : y < 20) :
    lv closed T N W w (c + 1) y = ∑ x ∈ range 20, lv closed T N W w c x * ev (letAt closed T w c) (N c) W x y := by
  rw [Finset.sum_range]
  simp only [lv, hy, dif_pos, prodFrom, Matrix.mul_apply, zero_add, Fin.is_lt, tierMat, mat, Fin.eta]

theorem rv_succ (c : ℕ) (hc : c < T) (x : ℕ) (hx : x < 20) :
    rv closed T N W w c x = ∑ y ∈ range 20, rv closed T N W w (c + 1) y * ev (letAt closed T w c) (N c) W x y := by
  rw [Finset.sum_range]
  simp only [rv, hx, dif_pos, Fin.is_lt, Fin.eta]
  rw [show T - c = 1 + (T - (c + 1)) by omega, prodFrom_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp [prodFrom, tierMat, mat, mul_comm]

theorem val_split (c : ℕ) (hc : c ≤ T) :
    EL.S58.val closed T N W w = ∑ x ∈ range 20, lv closed T N W w c x * rv closed T N W w c x := by
  rw [Finset.sum_range]
  unfold EL.S58.val
  conv_lhs => rw [show T = c + (T - c) by omega]
  rw [show tierMat closed (c + (T - c)) N W w = tierMat closed T N W w by rw [show c + (T - c) = T by omega],
    prodFrom_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [lv, rv]

variable (hv : Valid closed T w)
include hv

theorem lv_supp (c : ℕ) (hc : c ≤ T) (x : ℕ) (hx : x < 20) (h : (levN x : ℤ) ≠ lvl closed T w c) :
    lv closed T N W w c x = 0 := by
  simp only [lv, hx, dif_pos]
  exact prefix_support closed T N W w hv c hc ⟨x, hx⟩ h

theorem ev_supp (c : ℕ) (hc : c < T) (n : ℝ) (x y : ℕ) (hx : x < 20) (hy : y < 20)
    (h : (levN y : ℤ) ≠ levN x + shOf (letAt closed T w c)) : ev (letAt closed T w c) n W x y = 0 := by
  by_contra hne
  obtain ⟨e, he, h1, h2⟩ := key_of_ne (letAt closed T w c) n W ⟨x, hx⟩ ⟨y, hy⟩ hne
  have := entry_shift _ (tierType_lt closed T c) _ (letAt_mem hv hc) e he
  rw [h1, h2] at this; exact h this

theorem lvl_succ (c : ℕ) : lvl closed T w (c + 1) = lvl closed T w c + shOf (letAt closed T w c) := by
  unfold lvl; rw [Finset.sum_range_succ]; ring

end

section
variable (closed : Bool) (m : ℕ) (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ) (w : ℕ → ℕ)
  (hv : Valid closed (m + 4) w) (hc : Connected closed (m + 4) w) (hW : WstarT (fun u => (N u : ℝ)) (m + 4) ≤ W)
include hv

theorem mid_letter (c : ℕ) (h1 : 1 ≤ c) (h2 : c ≤ m + 2) : midOK (letAt closed (m + 4) w c) = true := by
  have hm := letAt_mem hv (show c < m + 4 by omega)
  have ht : tierType closed (m + 4) c = 1 := by
    unfold tierType; rw [if_neg (by omega), if_neg (by simp; omega)]
  rw [ht] at hm
  obtain ⟨i, hi, he⟩ := EL.PrefixKP.mem_getD _ _ hm
  rw [he]; exact mid_ok i (by have : (dbOf 1).length = 728 := EL.PrefixKP.midL_len
                              omega)

theorem start_letter : startOK' (startSt closed).val (letAt closed (m + 4) w 0) = true := by
  have hm := letAt_mem hv (show 0 < m + 4 by omega)
  cases closed
  · have ht : tierType false (m + 4) 0 = 1 := by simp [tierType]
    rw [ht] at hm
    obtain ⟨i, hi, he⟩ := EL.PrefixKP.mem_getD _ _ hm
    rw [he]; exact open_ok i (by have : (dbOf 1).length = 728 := EL.PrefixKP.midL_len
                                 omega)
  · have ht : tierType true (m + 4) 0 = 0 := by simp [tierType]
    rw [ht] at hm
    exact List.all_eq_true.1 starts_ok _ hm

theorem last_letter : lastOK (letAt closed (m + 4) w (m + 3)) = true := by
  have hm := letAt_mem hv (show m + 3 < m + 4 by omega)
  have ht : tierType closed (m + 4) (m + 3) = 2 := by simp [tierType]
  rw [ht] at hm
  exact List.all_eq_true.1 lasts_ok _ hm

include hc

/-- an internal cut is at level 1 or 2, or no state is at its level -/
theorem lvl_cases (c : ℕ) (h1 : 1 ≤ c) (h2 : c < m + 4) : lvl closed (m + 4) w c = 1 ∨ lvl closed (m + 4) w c = 2 ∨
    ∀ x, (levN x : ℤ) ≠ lvl closed (m + 4) w c := by
  have h := hc c h1 h2
  by_cases a : lvl closed (m + 4) w c = 1
  · exact Or.inl a
  by_cases b : lvl closed (m + 4) w c = 2
  · exact Or.inr (Or.inl b)
  · right; right; intro x hx
    have := levN_le x
    omega

include hN hW

/-- **(B_L)**: the left rows of every connected word lie in the cones -/
theorem left_inv (c : ℕ) (h1 : 1 ≤ c) (h2 : c ≤ m + 2) :
    (lvl closed (m + 4) w c = 1 → CL1 (2 * prI (fun u => (N u : ℝ)) 0 c - 1) (lv closed (m + 4) N W w c)) ∧
      (lvl closed (m + 4) w c = 2 → CL2 (lv closed (m + 4) N W w c)) := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  induction c, h1 using Nat.le_induction with
  | base =>
    have hD := EL.S139.dom_S139 _ hn m W hW
    have h := start_cone _ _ (start_letter closed m w hv) _ _ _ W hD (lv closed (m + 4) N W w 1) (fun y hy => by
      simp [lv, hy, prodFrom, tierMat, mat])
    have e : 2 * prI (fun u => (N u : ℝ)) 0 1 - 1 = 2 * (N 0 : ℝ) + 1 := by
      have h : prI (fun u => (N u : ℝ)) 0 (0 + 1) = (N 0 : ℝ) + 1 := by rw [prI_succ _ _ _ le_rfl, prI_self]; ring
      rw [zero_add] at h; rw [h]; ring
    rw [e]; exact ⟨fun _ => h.1, fun _ => h.2⟩
  | succ s h1 ih =>
    have ih := ih (by omega)
    have hD := domL _ hn m W hW s h1 (by omega)
    have hM := mid_letter closed m w hv s h1 (by omega)
    have hl := fun y hy => lv_succ closed (m + 4) N W w s y hy
    have e : 2 * prI (fun u => (N u : ℝ)) 0 (s + 1) - 1 =
        2 * (((N s : ℝ) + 1) * (prI (fun u => (N u : ℝ)) 0 s - 1 + 1)) - 1 := by
      rw [prI_succ _ _ _ (by omega)]; ring
    have e' : 2 * prI (fun u => (N u : ℝ)) 0 s - 1 = 2 * (prI (fun u => (N u : ℝ)) 0 s - 1) + 1 := by ring
    rw [e]; rw [e'] at ih
    have hsup := fun x hx => lv_supp closed (m + 4) N W w hv s (by omega) x hx
    rcases lvl_cases closed m w hv hc s h1 (by omega) with hs | hs | hs
    · have S : Supp 1 (lv closed (m + 4) N W w s) := fun x hx h => hsup x hx (by rw [hs]; exact_mod_cast h)
      exact ⟨fun _ => left11 _ _ _ _ W hD hM _ _ S (ih.1 hs) hl, fun _ => left12 _ _ _ _ W hD hM _ _ S (ih.1 hs) hl⟩
    · have S : Supp 2 (lv closed (m + 4) N W w s) := fun x hx h => hsup x hx (by rw [hs]; exact_mod_cast h)
      exact ⟨fun _ => (left21 _ _ _ _ W hD hM _ _ S (ih.2 hs) hl).1, fun _ => left22 _ _ _ _ W hD hM _ _ S (ih.2 hs) hl⟩
    · have z : ∀ y < 20, lv closed (m + 4) N W w (s + 1) y = 0 := fun y hy => by
        rw [hl y hy]; exact Finset.sum_eq_zero (fun x hx => by rw [hsup x (Finset.mem_range.1 hx) (hs x), zero_mul])
      exact ⟨fun _ => CL1_zero _ _ (fun y hy _ => z y hy), fun _ => CL2_zero _ (fun y hy _ => z y hy)⟩

/-- **(B_R)**: the right columns of every connected word lie in the cones, k tiers before the last cut -/
theorem right_inv (k : ℕ) : ∀ c, c + k = m + 3 → 2 ≤ c →
    (lvl closed (m + 4) w c = 1 → CR1 (rv closed (m + 4) N W w c)) ∧
      (lvl closed (m + 4) w c = 2 → 3 ≤ c →
        CR2 (2 * prI (fun u => (N u : ℝ)) 2 c - 1) (rv closed (m + 4) N W w c)) := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  have h0 : ∀ u, 0 ≤ (fun u => (N u : ℝ)) u := fun u => by linarith [hn u]
  induction k with
  | zero =>
    intro c hck h2
    obtain rfl : c = m + 3 := by omega
    have hD := domLast _ hn m W hW
    have h := last_cone _ (last_letter closed m w hv) _ _ _ W hD (rv closed (m + 4) N W w (m + 3)) (fun x hx => by
      simp [rv, hx, show m + 4 - (m + 3) = 1 by omega, prodFrom, tierMat, mat])
    rw [show 2 * (prI (fun u => (N u : ℝ)) 2 (m + 3) - 1) + 1 = 2 * prI (fun u => (N u : ℝ)) 2 (m + 3) - 1 by ring] at h
    exact ⟨fun _ => h.1, fun _ _ => h.2⟩
  | succ k ih =>
    intro c hck h2
    have ih := ih (c + 1) (by omega) (by omega)
    have hM := mid_letter closed m w hv c (by omega) (by omega)
    have hD1 := dom1 _ hn m W hW c (by omega) (by omega)
    -- the column at c + 1 restricted to its level
    set r' : ℕ → ℝ := fun y => if (levN y : ℤ) = lvl closed (m + 4) w (c + 1) then rv closed (m + 4) N W w (c + 1) y else 0
      with hr'
    have hr : ∀ x < 20, (levN x : ℤ) = lvl closed (m + 4) w c → rv closed (m + 4) N W w c x =
        ∑ y ∈ range 20, r' y * ev (letAt closed (m + 4) w c) (N c) W x y := by
      intro x hx hlx
      rw [rv_succ closed (m + 4) N W w c (by omega) x hx]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      by_cases hy' : (levN y : ℤ) = lvl closed (m + 4) w (c + 1)
      · simp only [hr', if_pos hy']
      · rw [ev_supp closed (m + 4) W w hv c (by omega) _ x y hx (Finset.mem_range.1 hy)
          (by rw [hlx, ← lvl_succ closed (m + 4) w hv c]; exact hy')]; simp
    have e : 2 * prI (fun u => (N u : ℝ)) 2 (c + 1) - 1 =
        2 * (((N c : ℝ) + 1) * (prI (fun u => (N u : ℝ)) 2 c - 1 + 1)) - 1 := by
      rw [prI_succ _ _ _ (by omega)]; ring
    have e' : 2 * prI (fun u => (N u : ℝ)) 2 c - 1 = 2 * (prI (fun u => (N u : ℝ)) 2 c - 1) + 1 := by ring
    rw [e']
    rcases lvl_cases closed m w hv hc (c + 1) (by omega) (by omega) with hs | hs | hs
    · have S : Supp 1 r' := fun x hx h => by simp only [hr']; rw [if_neg (by rw [hs]; exact_mod_cast h)]
      have hC : CR1 r' := by
        have := ih.1 hs
        simpa [CR1, hr', hs, show levN 5 = 1 by decide, show levN 6 = 1 by decide, show levN 8 = 1 by decide,
          show levN 9 = 1 by decide] using this
      refine ⟨fun hl => right11 _ _ _ _ W hD1 hM _ r' S hC (fun x hx h => hr x hx (by rw [hl, h]; rfl)), fun hl h3 => ?_⟩
      exact right21 _ _ _ _ W (domR _ hn m W hW c h3 (by omega)) hM _ r' S hC (fun x hx h => hr x hx (by rw [hl, h]; rfl))
    · have S : Supp 2 r' := fun x hx h => by simp only [hr']; rw [if_neg (by rw [hs]; exact_mod_cast h)]
      have hC : CR2 (2 * (((N c : ℝ) + 1) * (prI (fun u => (N u : ℝ)) 2 c - 1 + 1)) - 1) r' := by
        have := ih.2 hs (by omega)
        rw [e] at this
        simpa [CR2, hr', hs, show levN 10 = 2 by decide, show levN 11 = 2 by decide, show levN 12 = 2 by decide,
          show levN 13 = 2 by decide, show levN 14 = 2 by decide, show levN 15 = 2 by decide,
          show levN 16 = 2 by decide, show levN 17 = 2 by decide, show levN 18 = 2 by decide] using this
      refine ⟨fun hl => ?_, fun hl h3 => ?_⟩
      · refine right12 _ _ _ _ W hD1 hM _ r' S (CR2_mono _ _ ?_ r' hC) (fun x hx h => hr x hx (by rw [hl, h]; rfl))
        have := prI_ge_one _ h0 2 c
        have := hn c
        simp only at *
        nlinarith
      · exact right22 _ _ _ _ W (domR _ hn m W hW c h3 (by omega)) hM _ r' S hC
          (fun x hx h => hr x hx (by rw [hl, h]; rfl))
    · have z : ∀ x < 20, (levN x : ℤ) = lvl closed (m + 4) w c → rv closed (m + 4) N W w c x = 0 := fun x hx h => by
        rw [hr x hx h]; exact Finset.sum_eq_zero (fun y _ => by simp only [hr']; rw [if_neg (hs y), zero_mul])
      exact ⟨fun hl => CR1_zero _ (fun x hx h => z x hx (by rw [hl, h]; rfl)),
        fun hl _ => CR2_zero _ _ (fun x hx h => z x hx (by rw [hl, h]; rfl))⟩

/-- **Theorem S98** (the bounce class): for T = m + 4 ≥ 4, integer sizes ≥ 1 and W ≥ W*, every connected word with a
bounce, with a closed or an open start, has value ≥ 0 -/
theorem S98_bounce (hb : Bounce closed (m + 4) w) : 0 ≤ EL.S58.val closed (m + 4) N W w := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  obtain ⟨t, h1, h2, l2, l1⟩ := hb
  have hL := (left_inv closed m N hN W w hv hc hW t h1 (by omega)).2 l2
  have hR := (right_inv closed m N hN W w hv hc hW (m + 2 - t) (t + 1) (by omega) (by omega)).1 l1
  have S : Supp 2 (lv closed (m + 4) N W w t) := fun x hx h =>
    lv_supp closed (m + 4) N W w hv t (by omega) x hx (by rw [l2]; exact_mod_cast h)
  obtain ⟨⟨-, c2, c3⟩, z1, z2, z3, z4, z7⟩ := left21 _ _ _ _ W (dom1 _ hn m W hW t h1 (by omega))
    (mid_letter closed m w hv t h1 (by omega)) _ _ S hL (fun y hy => lv_succ closed (m + 4) N W w t y hy)
  have S1 : ∀ x < 20, levN x ≠ 1 → lv closed (m + 4) N W w (t + 1) x = 0 := fun x hx h =>
    lv_supp closed (m + 4) N W w hv (t + 1) (by omega) x hx (by rw [l1]; exact_mod_cast h)
  rw [val_split closed (m + 4) N W w (t + 1) (by omega), sum_lev1 _ (fun x hx h => by rw [S1 x hx h, zero_mul]),
    z1, z2, z3, z4, z7]
  beta_reduce at c2 c3 z1 z2 z3 z4 z7
  rw [z4, abs_zero, add_zero] at c2; rw [z7, abs_zero, add_zero] at c3
  have k1 := EL.S98.lin_cone _ _ 0 _ _ 0 0 le_rfl (by simpa using c2) hR.1 (by simp)
  have k2 := EL.S98.lin_cone _ _ 0 _ _ 0 0 le_rfl (by simpa using c3) hR.2 (by simp)
  linarith

end

end EL.S98
