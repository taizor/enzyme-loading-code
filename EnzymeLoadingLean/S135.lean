/-
  Phase 42: **Proposition S135** (closed words that rise at 1 ≤ j ≤ L - 3): for T = m + 4 (L = m + 3) and W ≥ W* every
  connected word of a closed path without a bounce that goes from level 1 to level 2 at a tier j with 1 ≤ j ≤ m has value
  ≥ 0 (`S135_class` for the rows, `S135_word` for the words of Proposition S58; all stored letters).
-/
import EnzymeLoadingLean.S135RiseInv
import EnzymeLoadingLean.S98

set_option Elab.async false

namespace EL.S135
open Finset EL EL.Words EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139 EL.S98 EL.Support EL.S64 EL.Path EL.PrefixKP

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (hint : ∀ u, n u = 1 ∨ 2 ≤ n u)
  (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m)
include hn hW hint hj1 hjm

/-- the errors after the rise: ρ, θ at the cut t -/
theorem theta_facts :
    let V := W - XT n j
    0 < V ∧ 0 ≤ XT n j / V ∧ XT n j / V ≤ 1 ∧ 2 * (XT n j / V) ≤ XT n j * (ZT n j + 2) / V ∧
      n (m + 3) * (XT n (m + 2) + eps (m + 2) + XT n j * (ZT n j + 2) / V * prI n (j + 1) (m + 3)) ≤ W := by
  intro V
  obtain ⟨hV, hK⟩ := V_pos n hn m W hW hint j hj1 hjm
  have hX := (XZ_bounds n hn j).2.2.2.2.2
  have hZ := (XZ_bounds n hn j).2.2.1
  have hM := M_ge4 n hn m j hjm
  have hc := hn (m + 3)
  refine ⟨hV, div_nonneg (by linarith) hV.le, ?_, ?_, ?_⟩
  · rw [div_le_one hV]
    have a1 : 2 * 4 ≤ (n (m + 3) + 1) * prI n (j + 1) (m + 3) := mul_le_mul (by linarith) hM (by norm_num) (by linarith)
    have a2 := mul_le_mul_of_nonneg_right a1 (by linarith : 0 ≤ XT n j)
    show XT n j ≤ W - XT n j
    linarith
  · rw [mul_div_assoc', mul_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hV.le
  · have h := slack_glob n hn m W hW hint j hj1 hjm
    have e : n (m + 3) * (XT n j * (ZT n j + 2) / V * prI n (j + 1) (m + 3)) ≤ W - n (m + 3) * (XT n (m + 2) + eps (m + 2)) := by
      rw [show n (m + 3) * (XT n j * (ZT n j + 2) / V * prI n (j + 1) (m + 3)) =
        n (m + 3) * prI n (j + 1) (m + 3) * (XT n j * (ZT n j + 2)) / V by ring, div_le_iff₀ hV]
      exact h
    linarith

/-- **the invariant after the rise** -/
theorem post_inv (π0 : ℕ → ℝ) (h0 : Inv2 n m j (XT n j * (ZT n j + 2) / (W - XT n j)) (XT n j / (W - XT n j)) π0) :
    ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) → j + ws.length ≤ m + 2 →
      Inv2 n m (j + ws.length) (XT n j * (ZT n j + 2) / (W - XT n j) * prI n (j + 1) (j + ws.length + 1))
        (XT n j / (W - XT n j)) (post n W j π0 ws)
  | [], _, _ => by simpa [prI_self, post] using h0
  | M :: ws, hws, hlen => by
    obtain ⟨hV, r0, r1, r2, r3⟩ := theta_facts n hn m W hW hint j hj1 hjm
    have hl : (M :: ws).length = ws.length + 1 := rfl
    rw [hl] at hlen ⊢
    have ih := post_inv π0 h0 ws (fun M' h => hws M' (List.mem_cons_of_mem _ h)) (by omega)
    set t := j + ws.length with ht
    set V := W - XT n j
    set θ := XT n j * (ZT n j + 2) / V
    have hP := fun a b => prI_ge_one n (n0' n hn) a b
    have hθ0 : 0 ≤ θ := by linarith
    have ht1 : t ≤ m + 1 := by omega
    have eP : θ * prI n (j + 1) (t + 1 + 1) = (n (t + 1) + 1) * (θ * prI n (j + 1) (t + 1)) := by
      rw [prI_succ n _ _ (by omega)]; ring
    have hx := hn (t + 1)
    have hc := hn (m + 3)
    rw [show j + (ws.length + 1) = t + 1 by omega, eP]
    refine Inv2_step n hn m t _ _ W r0 ?_ ht1 ?_ _ ih M (hws M List.mem_cons_self) (W_ge_3n n hn m W hW (t + 1) (by omega)) ?_
    · have := mul_le_mul_of_nonneg_left (hP (j + 1) (t + 1)) hθ0; linarith
    · have h := slack_stop n hn m W hW hint j hj1 hjm t (by omega) ht1
      unfold Good
      rw [show (n (m + 3) + 1) * ((n (t + 1) * (θ * prI n (j + 1) (t + 1)) + 2 * (XT n j / V)) * prI n (t + 1 + 1) (m + 3)) =
        (n (m + 3) + 1) * prI n (t + 1 + 1) (m + 3) *
          (XT n j * (n (t + 1) * ((ZT n j + 2) * prI n (j + 1) (t + 1)) + 2)) / V by ring, div_le_iff₀ hV]
      exact h
    · have a1 := XT_mono n hn (t + 1) (m + 2) (by omega)
      have a2 := hP (t + 1 + 1) (m + 2 + 1)
      have a3 := (XZ_bounds n hn (t + 1)).2.2.2.2.2
      have a4 : XT n (t + 1) ≤ XT n (m + 2) := by nlinarith
      have a5 : prI n (j + 1) (t + 1 + 1) ≤ prI n (j + 1) (m + 3) := by
        rw [prI_split' n (j + 1) (t + 1 + 1) (m + 3) (by omega) (by omega)]
        have := hP (t + 1 + 1) (m + 3); have := hP (j + 1) (t + 1 + 1); nlinarith
      have a6 := mul_le_mul_of_nonneg_left a5 hθ0
      have a7 := (eps_bounds (m + 2)).1
      have a8 : 0 ≤ XT n (m + 2) + eps (m + 2) + θ * prI n (j + 1) (m + 3) := by
        have := mul_nonneg hθ0 (by linarith [hP (j + 1) (m + 3)] : 0 ≤ prI n (j + 1) (m + 3)); linarith
      have a9 := mul_le_mul_of_nonneg_right hc a8
      rw [← eP]; linarith

/-- **Proposition S135, the rows**: first letter F, letters ws before the rise, the rise M at tier j = |ws| + 1, letters ws'
after the rise, last letter k -/
theorem S135_class (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hj : j = ws.length + 1)
    (M : Ent) (hM : M ∈ TierDB.midL) (ws' : List Ent) (hws' : ∀ M ∈ ws', M ∈ TierDB.midL) (hl : j + ws'.length = m + 2)
    (k : Nat) (hk : k < 271) :
    0 ≤ ∑ x ∈ Ico 10 19, post n W j (pi0 n W F ws M) ws' x * ev (TierDB.lastL.getD k []) (n (m + 3)) W x 19 := by
  obtain ⟨hV, r0, r1, r2, r3⟩ := theta_facts n hn m W hW hint j hj1 hjm
  have h := post_inv n hn m W hW hint j hj1 hjm _ (rise_inv n hn m W hW hint F hF ws hws M hM j hj hjm) ws' hws' (by omega)
  rw [hl] at h
  obtain ⟨hK, h1, h2⟩ := h
  have hρ : 2 * (XT n j / (W - XT n j)) ≤ XT n j * (ZT n j + 2) / (W - XT n j) * prI n (j + 1) (m + 2 + 1) := by
    have := mul_le_mul_of_nonneg_left (prI_ge_one n (n0' n hn) (j + 1) (m + 2 + 1)) (by linarith : 0 ≤ XT n j * (ZT n j + 2) / (W - XT n j))
    linarith
  exact last2_sound (n 0) _ W (dom_S139 n hn m W hW) k hk _ hK
    (fin4 n hn m W hW _ _ _ _ _ _ r0 hρ r1 (by linarith) h1) (fin4 n hn m W hW _ _ _ _ _ _ r0 hρ r1 (by linarith) h2)
end

/-! ### the words of Proposition S58 -/

/-- the letters of the tiers a + k - 1, …, a -/
def lst (f : ℕ → Ent) (a : ℕ) : ℕ → List Ent
  | 0 => []
  | k + 1 => f (a + k) :: lst f a k
theorem lst_len (f : ℕ → Ent) (a k : ℕ) : (lst f a k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [lst, ih]
theorem lst_mem (f : ℕ → Ent) (a k : ℕ) (P : Ent → Prop) (h : ∀ c, a ≤ c → c < a + k → P (f c)) : ∀ M ∈ lst f a k, P M := by
  induction k with
  | zero => simp [lst]
  | succ k ih =>
    intro M hM
    simp only [lst, List.mem_cons] at hM
    rcases hM with rfl | hM
    · exact h _ (by omega) (by omega)
    · exact ih (fun c h1 h2 => h c h1 (by omega)) M hM

theorem sum_l1 (f : ℕ → ℝ) (h : ∀ x < 20, EL.Words.levN x ≠ 1 → f x = 0) :
    ∑ x ∈ range 20, f x = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [h 0 (by norm_num) (by decide), h 10 (by norm_num) (by decide), h 11 (by norm_num) (by decide), h 12 (by norm_num) (by decide),
    h 13 (by norm_num) (by decide), h 14 (by norm_num) (by decide), h 15 (by norm_num) (by decide), h 16 (by norm_num) (by decide),
    h 17 (by norm_num) (by decide), h 18 (by norm_num) (by decide), h 19 (by norm_num) (by decide)]; ring
theorem sum_l2 (f : ℕ → ℝ) (h : ∀ x < 20, EL.Words.levN x ≠ 2 → f x = 0) :
    ∑ x ∈ range 20, f x = f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [h 0 (by norm_num) (by decide), h 1 (by norm_num) (by decide), h 2 (by norm_num) (by decide), h 3 (by norm_num) (by decide),
    h 4 (by norm_num) (by decide), h 5 (by norm_num) (by decide), h 6 (by norm_num) (by decide), h 7 (by norm_num) (by decide),
    h 8 (by norm_num) (by decide), h 9 (by norm_num) (by decide), h 19 (by norm_num) (by decide)]; ring

section
variable (m : ℕ) (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ) (w : ℕ → ℕ) (hv : EL.S58.Valid true (m + 4) w)

/-- the letter of tier c -/
def lt (m : ℕ) (w : ℕ → ℕ) (c : ℕ) : Ent := EL.S58.letAt true (m + 4) w c

include hv
theorem lt_mid (c : ℕ) (h1 : 1 ≤ c) (h2 : c ≤ m + 2) : lt m w c ∈ TierDB.midL := by
  have hm := EL.S58.letAt_mem hv (show c < m + 4 by omega)
  have ht : EL.Words.tierType true (m + 4) c = 1 := by
    unfold EL.Words.tierType; rw [ite_eq_right (by omega), ite_eq_right (by simp; omega)]
  rw [ht] at hm; exact hm
theorem lt_first : lt m w 0 ∈ TierDB.firstL := by
  have hm := EL.S58.letAt_mem hv (show 0 < m + 4 by omega)
  have ht : EL.Words.tierType true (m + 4) 0 = 0 := by simp [EL.Words.tierType]
  rw [ht] at hm; exact hm
theorem lt_last : ∃ k < 271, lt m w (m + 3) = TierDB.lastL.getD k [] := by
  have hm := EL.S58.letAt_mem hv (show m + 3 < m + 4 by omega)
  have ht : EL.Words.tierType true (m + 4) (m + 3) = 2 := by simp [EL.Words.tierType]
  rw [ht] at hm
  obtain ⟨i, hi, he⟩ := EL.PrefixKP.mem_getD _ _ hm
  exact ⟨i, by have : (EL.Words.dbOf 2).length = 271 := by decide +kernel
               omega, he⟩

/-- the level-1 left rows are the rows `pre` -/
theorem lv_pre (k : ℕ) (hk : k ≤ m + 2) (hl : ∀ c, 1 ≤ c → c ≤ k + 1 → EL.S58.lvl true (m + 4) w c = 1) (y : ℕ) (h1 : 1 ≤ y) (h9 : y ≤ 9) :
    lv true (m + 4) N W w (k + 1) y = pre (fun u => (N u : ℝ)) W (lt m w 0) (lst (lt m w) 1 k) y := by
  have hy : lev1 y = true := by simp [lev1]; omega
  induction k generalizing y with
  | zero =>
    simp only [lst, pre, hy, ite_true]
    have : y < 20 := by omega
    simp [lv, this, EL.S58.prodFrom, EL.S58.tierMat, mat, EL.S58.startSt, lt]
  | succ k ih =>
    rw [lv_succ true (m + 4) N W w (k + 1) y (by omega)]
    have hs := fun x hx => lv_supp true (m + 4) N W w hv (k + 1) (by omega) x hx
    rw [sum_l1 _ (fun x hx h => by rw [hs x hx (by rw [hl (k + 1) (by omega) (by omega)]; exact_mod_cast h), zero_mul])]
    simp only [lst, pre, hy, ite_true, sum9, lst_len]
    have ih := fun x h1 h9 => ih (by omega) (fun c a b => hl c a (by omega)) x h1 h9 (by simp [lev1]; omega)
    rw [ih 1 (by norm_num) (by norm_num), ih 2 (by norm_num) (by norm_num), ih 3 (by norm_num) (by norm_num),
      ih 4 (by norm_num) (by norm_num), ih 5 (by norm_num) (by norm_num), ih 6 (by norm_num) (by norm_num),
      ih 7 (by norm_num) (by norm_num), ih 8 (by norm_num) (by norm_num), ih 9 (by norm_num) (by norm_num)]
    simp only [lt, Nat.add_comm 1 k]

/-- the level-2 left rows after a rise at tier j = k + 1 -/
theorem lv_post (k : ℕ) (hk : k + 1 ≤ m + 2) (hl : ∀ c, 1 ≤ c → c ≤ k + 1 → EL.S58.lvl true (m + 4) w c = 1) (q : ℕ) (hq : k + 1 + q ≤ m + 2)
    (hl2 : ∀ c, k + 2 ≤ c → c ≤ k + 2 + q → EL.S58.lvl true (m + 4) w c = 2) (y : ℕ) (h1 : 10 ≤ y) (h9 : y ≤ 18) :
    lv true (m + 4) N W w (k + 2 + q) y = post (fun u => (N u : ℝ)) W (k + 1)
      (pi0 (fun u => (N u : ℝ)) W (lt m w 0) (lst (lt m w) 1 k) (lt m w (k + 1))) (lst (lt m w) (k + 2) q) y := by
  have hy : lev2 y = true := by simp [lev2]; omega
  induction q generalizing y with
  | zero =>
    simp only [lst, post, pi0, hy, ite_true, nv, lst_len]
    rw [show k + 2 + 0 = (k + 1) + 1 by ring, lv_succ true (m + 4) N W w (k + 1) y (by omega)]
    have hs := fun x hx => lv_supp true (m + 4) N W w hv (k + 1) (by omega) x hx
    rw [sum_l1 _ (fun x hx h => by rw [hs x hx (by rw [hl (k + 1) (by omega) (by omega)]; exact_mod_cast h), zero_mul])]
    have ih := fun x h1 h9 => lv_pre m N W w hv k (by omega) hl x h1 h9
    simp only [sum9]
    rw [ih 1 (by norm_num) (by norm_num), ih 2 (by norm_num) (by norm_num), ih 3 (by norm_num) (by norm_num),
      ih 4 (by norm_num) (by norm_num), ih 5 (by norm_num) (by norm_num), ih 6 (by norm_num) (by norm_num),
      ih 7 (by norm_num) (by norm_num), ih 8 (by norm_num) (by norm_num), ih 9 (by norm_num) (by norm_num)]
    rfl
  | succ q ih =>
    rw [show k + 2 + (q + 1) = (k + 2 + q) + 1 by ring, lv_succ true (m + 4) N W w (k + 2 + q) y (by omega)]
    have hs := fun x hx => lv_supp true (m + 4) N W w hv (k + 2 + q) (by omega) x hx
    rw [sum_l2 _ (fun x hx h => by rw [hs x hx (by rw [hl2 (k + 2 + q) (by omega) (by omega)]; exact_mod_cast h), zero_mul])]
    simp only [lst, post, hy, ite_true, nxt2, sum9', lst_len]
    have ih := fun x h1 h9 => ih (by omega) (fun c a b => hl2 c a (by omega)) x h1 h9 (by simp [lev2]; omega)
    rw [ih 10 (by norm_num) (by norm_num), ih 11 (by norm_num) (by norm_num), ih 12 (by norm_num) (by norm_num),
      ih 13 (by norm_num) (by norm_num), ih 14 (by norm_num) (by norm_num), ih 15 (by norm_num) (by norm_num),
      ih 16 (by norm_num) (by norm_num), ih 17 (by norm_num) (by norm_num), ih 18 (by norm_num) (by norm_num)]
    simp only [lt, show k + 1 + q + 1 = k + 2 + q by ring]

/-- a cut at which no state has the level of the word: the value is 0 -/
theorem val_dead (c : ℕ) (hc : c ≤ m + 4) (h : ∀ x, (EL.Words.levN x : ℤ) ≠ EL.S58.lvl true (m + 4) w c) :
    EL.S58.val true (m + 4) N W w = 0 := by
  rw [EL.S98.val_split true (m + 4) N W w c hc]
  exact Finset.sum_eq_zero (fun x hx => by
    rw [lv_supp true (m + 4) N W w hv c hc x (Finset.mem_range.1 hx) (h x), zero_mul])

/-- the level profile of a connected word without a bounce with a rise at tier j, or a cut without states -/
theorem profile (hc : EL.S58.Connected true (m + 4) w) (hnb : ¬ Bounce true (m + 4) w) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m + 2)
    (r1 : EL.S58.lvl true (m + 4) w j = 1) (r2 : EL.S58.lvl true (m + 4) w (j + 1) = 2) :
    (∃ c ≤ m + 4, ∀ x, (EL.Words.levN x : ℤ) ≠ EL.S58.lvl true (m + 4) w c) ∨
      ((∀ c, 1 ≤ c → c ≤ j → EL.S58.lvl true (m + 4) w c = 1) ∧ ∀ c, j + 1 ≤ c → c ≤ m + 3 → EL.S58.lvl true (m + 4) w c = 2) := by
  by_cases hd : ∃ c ≤ m + 4, ∀ x, (EL.Words.levN x : ℤ) ≠ EL.S58.lvl true (m + 4) w c
  · exact Or.inl hd
  right
  have lc : ∀ c, 1 ≤ c → c < m + 4 → EL.S58.lvl true (m + 4) w c = 1 ∨ EL.S58.lvl true (m + 4) w c = 2 := fun c h1 h2 => by
    rcases lvl_cases true m w hv hc c h1 h2 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ⟨c, h2.le, h⟩ hd
  -- level 2 stays
  have up : ∀ c, 1 ≤ c → EL.S58.lvl true (m + 4) w c = 2 → ∀ k, c + k ≤ m + 3 → EL.S58.lvl true (m + 4) w (c + k) = 2 := by
    intro c h1 h2 k
    induction k with
    | zero => intro _; exact h2
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      refine (lc (c + (k + 1)) (by omega) (by omega)).resolve_left (fun h => hnb ⟨c + k, by omega, by omega, ih, h⟩)
  refine ⟨fun c h1 h2 => (lc c h1 (by omega)).resolve_right (fun h => ?_), fun c h1 h2 => ?_⟩
  · have := up c h1 h (j - c) (by omega)
    rw [show c + (j - c) = j by omega, r1] at this; norm_num at this
  · have := up (j + 1) (by omega) r2 (c - (j + 1)) (by omega)
    rwa [show j + 1 + (c - (j + 1)) = c by omega] at this

include hN
/-- **Proposition S135** (Propositions S99 to S135): T = m + 4 ≥ 5, W ≥ W*(n₀, …, n_L), L = m + 3: every connected word of a
closed path without a bounce that rises at a tier j with 1 ≤ j ≤ L - 3 has value ≥ 0 -/
theorem S135_word (hc : EL.S58.Connected true (m + 4) w) (hnb : ¬ Bounce true (m + 4) w)
    (hW : WstarT (fun u => (N u : ℝ)) (m + 4) ≤ W) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (r1 : EL.S58.lvl true (m + 4) w j = 1) (r2 : EL.S58.lvl true (m + 4) w (j + 1) = 2) :
    0 ≤ EL.S58.val true (m + 4) N W w := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  have hint : ∀ u, (fun u => (N u : ℝ)) u = 1 ∨ 2 ≤ (fun u => (N u : ℝ)) u := fun u => by
    rcases Nat.lt_or_ge 1 (N u) with h | h
    · right; simp only; exact_mod_cast (show 2 ≤ N u by omega)
    · left; have := hN u; simp only; rw [show N u = 1 by omega]; norm_num
  rcases profile m w hv hc hnb j hj1 (by omega) r1 r2 with ⟨c, hc', h⟩ | ⟨p1, p2⟩
  · exact (val_dead m N W w hv c hc' h).ge
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, k + 1 + q = m + 2 := ⟨m + 2 - (k + 1), by omega⟩
  obtain ⟨i, hi, he⟩ := lt_last m w hv
  have key := S135_class (fun u => (N u : ℝ)) hn m W hW hint (k + 1) hj1 hjm (lt m w 0) (lt_first m w hv) (lst (lt m w) 1 k)
    (lst_mem _ _ _ (· ∈ TierDB.midL) (fun c h1 h2 => lt_mid m w hv c h1 (by omega))) (by rw [lst_len]) (lt m w (k + 1))
    (lt_mid m w hv _ hj1 (by omega)) (lst (lt m w) (k + 2) q)
    (lst_mem _ _ _ (· ∈ TierDB.midL) (fun c h1 h2 => lt_mid m w hv c (by omega) (by omega))) (by rw [lst_len]; omega) i hi
  rw [EL.S98.val_split true (m + 4) N W w (m + 3) (by omega)]
  have hs := fun x hx => lv_supp true (m + 4) N W w hv (m + 3) (by omega) x hx
  refine le_of_le_of_eq key ?_
  rw [← Finset.sum_subset (show Ico 10 19 ⊆ range 20 from fun x hx => by
    simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega) (fun x hx hx' => by
      rw [hs x (Finset.mem_range.1 hx) (by
        rw [p2 (m + 3) (by omega) le_rfl]
        simp only [Finset.mem_Ico, Finset.mem_range] at hx hx'
        have : ∀ x < 20, ¬ (10 ≤ x ∧ x < 19) → ((EL.Words.levN x : ℕ) : ℤ) ≠ 2 := by decide
        exact this x hx hx'), zero_mul])]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  simp only [Finset.mem_Ico] at hx
  have h := lv_post m N W w hv k (by omega) p1 q (by omega) (fun c a b => p2 c (by omega) (by omega)) x hx.1 (by omega)
  rw [show k + 2 + q = m + 3 by omega] at h
  rw [h, ← he]
  congr 1
  have : x < 20 := by omega
  simp [rv, this, show m + 4 - (m + 3) = 1 by omega, EL.S58.prodFrom, EL.S58.tierMat, mat, lt]
end

end EL.S135
