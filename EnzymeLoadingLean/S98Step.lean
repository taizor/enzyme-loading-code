/-
  Phase 40: Theorem S98, one letter: every stored letter maps the cones of one cut into the cones of the next cut
  (left rows forward, right columns backward), and the size bounds of the checks.
-/
import EnzymeLoadingLean.S98Cone
import EnzymeLoadingLean.S98Check
import EnzymeLoadingLean.S139Alive

namespace EL.S98
open Finset EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139 EL.Words EL.Path

theorem st_L1 (D : KE) : (L1 D).all (fun ψ => ψ.all (fun q => decide (q.1 < 20) && levN q.1 == 1)) = true := rfl
theorem st_L2 : L2.all (fun ψ => ψ.all (fun q => decide (q.1 < 20) && levN q.1 == 2)) = true := rfl
theorem st_R1 : R1.all (fun ψ => ψ.all (fun q => decide (q.1 < 20) && levN q.1 == 1)) = true := rfl
theorem st_R2 (D : KE) : (R2 D).all (fun ψ => ψ.all (fun q => decide (q.1 < 20) && levN q.1 == 2)) = true := rfl

theorem st_get {Ψ : List Fnl} {p : Nat} (h : Ψ.all (fun ψ => ψ.all (fun q => decide (q.1 < 20) && levN q.1 == p)) = true)
    (ψ : Fnl) (hψ : ψ ∈ Ψ) (q : Nat × KE) (hq : q ∈ ψ) : q.1 < 20 ∧ levN q.1 = p := by
  have := List.all_eq_true.1 (List.all_eq_true.1 h ψ hψ) q hq
  simpa using this

theorem blk_ev (M : Ent) (p q : Nat) (h : blkZ p q M = true) (n W : ℝ) (x y : Nat) (hx : levN x = p) (hy : levN y = q) :
    ev M n W x y = 0 := by
  apply ev_zero_of; intro e he h1 h2
  have := List.all_eq_true.1 h e he
  rw [h1, h2, hx, hy] at this; simp at this

section
variable (M : Ent) (a b c W : ℝ) (hD : Dom a b c W)

/-- the functionals of the next left row -/
theorem left_pull (l l' : ℕ → ℝ) (hl' : ∀ y < 20, l' y = ∑ x ∈ range 20, l x * ev M b W x y) (ψ : Fnl)
    (hψ : ∀ q ∈ ψ, q.1 < 20) :
    evF (yv a b c W) ψ l' = ∑ x ∈ range 20, l x * evR (yv a b c W) (pullL 1 M ψ x) :=
  pull_sum _ (fun x y => ev M b W x y) (pullL 1 M) (fun x => by simp [pullL, evR_cE'])
    (fun q ψ x => by simp only [pullL, List.foldr_cons, evR, yv1, ev]) l l' ψ (fun q hq => hl' _ (hψ q hq))

theorem right_pull (r r' : ℕ → ℝ) (ψ : Fnl) (hr : ∀ q ∈ ψ, r q.1 = ∑ y ∈ range 20, r' y * ev M b W q.1 y) :
    evF (yv a b c W) ψ r = ∑ y ∈ range 20, r' y * evR (yv a b c W) (pullR 1 M ψ y) :=
  pull_sum _ (fun y x => ev M b W x y) (pullR 1 M) (fun x => by simp [pullR, evR_cE'])
    (fun q ψ x => by simp only [pullR, List.foldr_cons, evR, yv1, ev]) r' r ψ hr

theorem CL1_zero (D : ℝ) (l : ℕ → ℝ) (h : ∀ y < 20, levN y = 1 → l y = 0) : CL1 D l := by
  unfold CL1
  rw [h 1 (by decide) (by decide), h 2 (by decide) (by decide), h 3 (by decide) (by decide), h 4 (by decide) (by decide),
    h 5 (by decide) (by decide), h 6 (by decide) (by decide), h 7 (by decide) (by decide), h 8 (by decide) (by decide),
    h 9 (by decide) (by decide)]; simp
theorem CL2_zero (l : ℕ → ℝ) (h : ∀ y < 20, levN y = 2 → l y = 0) : CL2 l := by
  unfold CL2
  rw [h 10 (by decide) (by decide), h 11 (by decide) (by decide), h 13 (by decide) (by decide),
    h 14 (by decide) (by decide)]; simp
theorem CR1_zero (l : ℕ → ℝ) (h : ∀ y < 20, levN y = 1 → l y = 0) : CR1 l := by
  unfold CR1
  rw [h 5 (by decide) (by decide), h 6 (by decide) (by decide), h 8 (by decide) (by decide),
    h 9 (by decide) (by decide)]; simp
theorem CR2_zero (D : ℝ) (l : ℕ → ℝ) (h : ∀ y < 20, levN y = 2 → l y = 0) : CR2 D l := by
  unfold CR2
  rw [h 10 (by decide) (by decide), h 11 (by decide) (by decide), h 12 (by decide) (by decide),
    h 13 (by decide) (by decide), h 14 (by decide) (by decide), h 15 (by decide) (by decide),
    h 16 (by decide) (by decide), h 17 (by decide) (by decide), h 18 (by decide) (by decide)]; simp

/-- a left row of level p through a letter without entries p → q vanishes on level q -/
theorem left_zero (p q : ℕ) (h : blkZ p q M = true) (l l' : ℕ → ℝ) (hs : Supp p l)
    (hl' : ∀ y < 20, l' y = ∑ x ∈ range 20, l x * ev M b W x y) (y : ℕ) (hy : y < 20) (hq : levN y = q) : l' y = 0 := by
  rw [hl' y hy]; apply Finset.sum_eq_zero; intro x hx
  by_cases hp : levN x = p
  · rw [blk_ev M p q h b W x y hp hq, mul_zero]
  · rw [hs x (Finset.mem_range.1 hx) hp, zero_mul]

theorem right_zero (p q : ℕ) (h : blkZ p q M = true) (r r' : ℕ → ℝ) (hs : Supp q r')
    (hr : ∀ x < 20, levN x = p → r x = ∑ y ∈ range 20, r' y * ev M b W x y) (x : ℕ) (hx : x < 20) (hp : levN x = p) :
    r x = 0 := by
  rw [hr x hx hp]; apply Finset.sum_eq_zero; intro y hy
  by_cases hq : levN y = q
  · rw [blk_ev M p q h b W x y hp hq, mul_zero]
  · rw [hs y (Finset.mem_range.1 hy) hq, zero_mul]

omit M in
include hD in
theorem Da_pos : 0 < evR (yv a b c W) Da := by rw [evR_Da]; linarith [hD.1]

variable (hM : midOK M = true)
include hD hM

theorem left11 (l l' : ℕ → ℝ) (hs : Supp 1 l) (hl : CL1 (2 * a + 1) l)
    (hl' : ∀ y < 20, l' y = ∑ x ∈ range 20, l x * ev M b W x y) : CL1 (2 * ((b + 1) * (a + 1)) - 1) l' := by
  simp only [midOK, Bool.and_eq_true] at hM
  have h := hM.1.1.1
  simp only [ok11, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h, -⟩
  · exact CL1_zero _ _ (left_zero M b W 1 1 h l l' hs hl')
  · rw [← evR_Dab a b c W]
    refine L1_sound a b c W Dab l' (fun ψ hψ => ?_)
    rw [left_pull M a b c W l l' hl' ψ (fun q hq => (st_get (st_L1 Dab) ψ hψ q hq).1)]
    exact onL1_sound a b c W hD Da (Da_pos a b c W hD) _ (List.all_eq_true.1 h ψ hψ) l hs (by rw [evR_Da]; exact hl)

theorem left12 (l l' : ℕ → ℝ) (hs : Supp 1 l) (hl : CL1 (2 * a + 1) l)
    (hl' : ∀ y < 20, l' y = ∑ x ∈ range 20, l x * ev M b W x y) : CL2 l' := by
  simp only [midOK, Bool.and_eq_true] at hM
  have h := hM.1.1.2
  simp only [ok12, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h, -⟩
  · exact CL2_zero _ (left_zero M b W 1 2 h l l' hs hl')
  · refine L2_sound a b c W l' (fun ψ hψ => ?_)
    rw [left_pull M a b c W l l' hl' ψ (fun q hq => (st_get st_L2 ψ hψ q hq).1)]
    exact onL1_sound a b c W hD Da (Da_pos a b c W hD) _ (List.all_eq_true.1 h ψ hψ) l hs (by rw [evR_Da]; exact hl)

theorem left22 (l l' : ℕ → ℝ) (hs : Supp 2 l) (hl : CL2 l)
    (hl' : ∀ y < 20, l' y = ∑ x ∈ range 20, l x * ev M b W x y) : CL2 l' := by
  simp only [midOK, Bool.and_eq_true] at hM
  have h := hM.1.2
  simp only [ok22, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h, -⟩
  · exact CL2_zero _ (left_zero M b W 2 2 h l l' hs hl')
  · refine L2_sound a b c W l' (fun ψ hψ => ?_)
    rw [left_pull M a b c W l l' hl' ψ (fun q hq => (st_get st_L2 ψ hψ q hq).1)]
    exact onL2_sound a b c W hD _ (List.all_eq_true.1 h ψ hψ) l hs hl

/-- the bounce: the row lands on the block, dominated -/
theorem left21 (l l' : ℕ → ℝ) (hs : Supp 2 l) (hl : CL2 l)
    (hl' : ∀ y < 20, l' y = ∑ x ∈ range 20, l x * ev M b W x y) :
    CL1 (2 * ((b + 1) * (a + 1)) - 1) l' ∧ l' 1 = 0 ∧ l' 2 = 0 ∧ l' 3 = 0 ∧ l' 4 = 0 ∧ l' 7 = 0 := by
  simp only [midOK, Bool.and_eq_true] at hM
  have h := hM.2
  simp only [ok21, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨h, -⟩, hz⟩
  · have z := left_zero M b W 2 1 h l l' hs hl'
    exact ⟨CL1_zero _ _ z, z 1 (by decide) (by decide), z 2 (by decide) (by decide), z 3 (by decide) (by decide),
      z 4 (by decide) (by decide), z 7 (by decide) (by decide)⟩
  · have z : ∀ y < 20, y ∈ [1, 2, 3, 4, 7] → l' y = 0 := by
      intro y hy hym
      rw [hl' y hy, sum_lev2 _ (fun x hx hn => by rw [hs x hx hn, zero_mul])]
      have e : ∀ x ∈ [10, 11, 12, 13, 14, 15, 16, 17, 18], ev M b W x y = 0 := fun x hx => by
        have := zeroB_sound' a b c W hD _ (List.all_eq_true.1 (List.all_eq_true.1 hz x hx) y hym)
        simp only [evR, yv1] at this; exact this
      rw [e 10 (by simp), e 11 (by simp), e 12 (by simp), e 13 (by simp), e 14 (by simp), e 15 (by simp),
        e 16 (by simp), e 17 (by simp), e 18 (by simp)]; simp
    refine ⟨?_, z 1 (by decide) (by simp), z 2 (by decide) (by simp), z 3 (by decide) (by simp),
      z 4 (by decide) (by simp), z 7 (by decide) (by simp)⟩
    rw [← evR_Dab a b c W]
    refine L1_sound a b c W Dab l' (fun ψ hψ => ?_)
    rw [left_pull M a b c W l l' hl' ψ (fun q hq => (st_get (st_L1 Dab) ψ hψ q hq).1)]
    exact onL2_sound a b c W hD _ (List.all_eq_true.1 h ψ hψ) l hs hl

theorem right11 (r r' : ℕ → ℝ) (hs : Supp 1 r') (h' : CR1 r')
    (hr : ∀ x < 20, levN x = 1 → r x = ∑ y ∈ range 20, r' y * ev M b W x y) : CR1 r := by
  simp only [midOK, Bool.and_eq_true] at hM
  have h := hM.1.1.1
  simp only [ok11, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · exact CR1_zero _ (right_zero M b W 1 1 h r r' hs hr)
  · refine R1_sound a b c W r (fun ψ hψ => ?_)
    have st := st_get st_R1 ψ hψ
    rw [right_pull M a b c W r r' ψ (fun q hq => hr _ (st q hq).1 (st q hq).2)]
    exact onR1_sound a b c W hD _ (List.all_eq_true.1 h ψ hψ) r' (fun x hx hn => by rw [hs x hx hn, zero_mul]) h'

theorem right12 (r r' : ℕ → ℝ) (hs : Supp 2 r') (h' : CR2 (2 * b + 1) r')
    (hr : ∀ x < 20, levN x = 1 → r x = ∑ y ∈ range 20, r' y * ev M b W x y) : CR1 r := by
  simp only [midOK, Bool.and_eq_true] at hM
  have h := hM.1.1.2
  simp only [ok12, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · exact CR1_zero _ (right_zero M b W 1 2 h r r' hs hr)
  · refine R1_sound a b c W r (fun ψ hψ => ?_)
    have st := st_get st_R1 ψ hψ
    rw [right_pull M a b c W r r' ψ (fun q hq => hr _ (st q hq).1 (st q hq).2)]
    exact onR2_sound a b c W hD Db (by rw [evR_Db]; linarith [hD.2.1]) _ (List.all_eq_true.1 h ψ hψ) r'
      (fun x hx hn => by rw [hs x hx hn, zero_mul]) (by rw [evR_Db]; exact h')

theorem right22 (r r' : ℕ → ℝ) (hs : Supp 2 r') (h' : CR2 (2 * ((b + 1) * (a + 1)) - 1) r')
    (hr : ∀ x < 20, levN x = 2 → r x = ∑ y ∈ range 20, r' y * ev M b W x y) : CR2 (2 * a + 1) r := by
  have hp := Da_pos a b c W hD
  simp only [midOK, Bool.and_eq_true] at hM
  have h := hM.1.2
  simp only [ok22, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · exact CR2_zero _ _ (right_zero M b W 2 2 h r r' hs hr)
  · rw [← evR_Da a b c W]
    refine R2_sound a b c W Da hp.le r (fun ψ hψ => ?_)
    have st := st_get (st_R2 Da) ψ hψ
    rw [right_pull M a b c W r r' ψ (fun q hq => hr _ (st q hq).1 (st q hq).2)]
    exact onR2_sound a b c W hD Dab (by rw [evR_Dab]; nlinarith [hD.1, hD.2.1]) _ (List.all_eq_true.1 h ψ hψ) r'
      (fun x hx hn => by rw [hs x hx hn, zero_mul]) (by rw [evR_Dab]; exact h')

theorem right21 (r r' : ℕ → ℝ) (hs : Supp 1 r') (h' : CR1 r')
    (hr : ∀ x < 20, levN x = 2 → r x = ∑ y ∈ range 20, r' y * ev M b W x y) : CR2 (2 * a + 1) r := by
  have hp := Da_pos a b c W hD
  simp only [midOK, Bool.and_eq_true] at hM
  have h := hM.2
  simp only [ok21, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨-, h⟩, -⟩
  · exact CR2_zero _ _ (right_zero M b W 2 1 h r r' hs hr)
  · rw [← evR_Da a b c W]
    refine R2_sound a b c W Da hp.le r (fun ψ hψ => ?_)
    have st := st_get (st_R2 Da) ψ hψ
    rw [right_pull M a b c W r r' ψ (fun q hq => hr _ (st q hq).1 (st q hq).2)]
    exact onR1_sound a b c W hD _ (List.all_eq_true.1 h ψ hψ) r' (fun x hx hn => by rw [hs x hx hn, zero_mul]) h'

end

/-! ### starts and last letters -/

theorem start_cone (st : Nat) (M : Ent) (h : startOK' st M = true) (a b c W : ℝ) (hD : Dom a b c W) (l : ℕ → ℝ)
    (hl : ∀ y < 20, l y = ev M a W st y) : CL1 (2 * a + 1) l ∧ CL2 l := by
  simp only [startOK', Bool.and_eq_true] at h
  have key : ∀ ψ : Fnl, (∀ q ∈ ψ, q.1 < 20) → evF (yv a b c W) ψ l = evR (yv a b c W) (pullL 0 M ψ st) := by
    intro ψ hψ
    induction ψ with
    | nil => simp [evF, pullL, evR_cE']
    | cons q ψ ih =>
      have e : evF (yv a b c W) (q :: ψ) l = evR (yv a b c W) q.2 * l q.1 + evF (yv a b c W) ψ l := by simp [evF]
      rw [e, ih (fun q' hq' => hψ q' (List.mem_cons_of_mem _ hq')), hl _ (hψ q List.mem_cons_self)]
      simp only [pullL, List.foldr_cons, evR, yv0, ev]
  constructor
  · rw [← evR_Da a b c W]
    refine L1_sound a b c W Da l (fun ψ hψ => ?_)
    rw [key ψ (fun q hq => (st_get (st_L1 Da) ψ hψ q hq).1)]
    exact chkB_sound _ (List.all_eq_true.1 h.1 ψ hψ) a b c W hD
  · refine L2_sound a b c W l (fun ψ hψ => ?_)
    rw [key ψ (fun q hq => (st_get st_L2 ψ hψ q hq).1)]
    exact chkB_sound _ (List.all_eq_true.1 h.2 ψ hψ) a b c W hD

theorem last_cone (M : Ent) (h : lastOK M = true) (a b c W : ℝ) (hD : Dom a b c W) (r : ℕ → ℝ)
    (hr : ∀ x < 20, r x = ev M c W x 19) : CR1 r ∧ CR2 (2 * a + 1) r := by
  simp only [lastOK, Bool.and_eq_true] at h
  have key : ∀ ψ : Fnl, (∀ q ∈ ψ, q.1 < 20) → evF (yv a b c W) ψ r = evR (yv a b c W) (pullR 2 M ψ 19) := by
    intro ψ hψ
    induction ψ with
    | nil => simp [evF, pullR, evR_cE']
    | cons q ψ ih =>
      have e : evF (yv a b c W) (q :: ψ) r = evR (yv a b c W) q.2 * r q.1 + evF (yv a b c W) ψ r := by simp [evF]
      rw [e, ih (fun q' hq' => hψ q' (List.mem_cons_of_mem _ hq')), hr _ (hψ q List.mem_cons_self)]
      simp only [pullR, List.foldr_cons, evR, yv2, ev]
  constructor
  · refine R1_sound a b c W r (fun ψ hψ => ?_)
    rw [key ψ (fun q hq => (st_get st_R1 ψ hψ q hq).1)]
    exact chkB_sound _ (List.all_eq_true.1 h.1 ψ hψ) a b c W hD
  · rw [← evR_Da a b c W]
    refine R2_sound a b c W Da (by rw [evR_Da]; linarith [hD.1]) r (fun ψ hψ => ?_)
    rw [key ψ (fun q hq => (st_get (st_R2 Da) ψ hψ q hq).1)]
    exact chkB_sound _ (List.all_eq_true.1 h.2 ψ hψ) a b c W hD

/-! ### the size bounds -/

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
include hn

theorem beta_lb (L i : ℕ) (hi : i < L) :
    n i * M n L i * (c n i * (n L + 2) + 2 * d n i * (n L + 1)) ≤ beta n L i := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hP : P n L (i + 1) = M n L i * (n L + 1) := by rw [P_eq n L (i + 1) (by omega)]; rfl
  have hS : 0 ≤ ∑ j ∈ Ico (i + 1) L, n j * (if j % 2 = (L - 1) % 2 then P n L (j + 1) else M n L j) := by
    apply Finset.sum_nonneg; intro j hj
    apply mul_nonneg (h0 j); split_ifs
    · exact le_trans zero_le_one (prI_ge_one n h0 _ _)
    · exact le_trans zero_le_one (prI_ge_one n h0 _ _)
  unfold beta; rw [hP]; linarith

theorem prI2_ge (s : ℕ) (hs : 3 ≤ s) : 2 ≤ prI n 2 s := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  rw [prI_split' n 2 3 s (by omega) hs, show (3 : ℕ) = 2 + 1 from rfl, prI_succ n _ _ le_rfl, prI_self]
  have := prI_ge_one n h0 3 s; have := hn 2; nlinarith

include hW

/-- tier s of the left rows: Π = Π_{u < s} (n_u + 1) -/
theorem domL (s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ m + 1) : Dom (prI n 0 s - 1) (n s) 1 W := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hb := beta_le_W n hn m W hW s (by omega)
  have hl := beta_lb n hn (m + 3) s (by omega)
  have hcd := cd_bounds n hn s
  have hd : 1 ≤ d n s := hcd.2.resolve_left (by omega)
  have hP : prI n 0 s = c n s + d n s := by unfold c Pi; ring
  have hM : 2 ≤ M n (m + 3) s := by
    unfold M; rw [show m + 3 = m + 2 + 1 from rfl, prI_succ n _ _ (by omega)]
    have := prI_ge_one n h0 (s + 1) (m + 2); have := hn (m + 2); nlinarith
  have hns := hn s; have hnL := hn (m + 3)
  refine ⟨by linarith [hcd.1], hns, le_rfl, ?_⟩
  have e1 : 3 * c n s + 4 * d n s ≤ c n s * (n (m + 3) + 2) + 2 * d n s * (n (m + 3) + 1) := by nlinarith [hcd.1]
  have e2 : n s * 2 ≤ n s * M n (m + 3) s := mul_le_mul_of_nonneg_left hM (h0 s)
  have e3 := mul_le_mul e2 e1 (by linarith [hcd.1]) (by nlinarith)
  rw [hP]; nlinarith

/-- the bound of tier 2: W + 1 ≥ n₂ M (5 n_L + 8), M = Π_{3 ≤ u < L} (n_u + 1) -/
theorem W_tier2 : n 2 * prI n 3 (m + 3) * (5 * n (m + 3) + 8) ≤ W + 1 := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hb := beta_le_W n hn m W hW 2 (by omega)
  have hl := beta_lb n hn (m + 3) 2 (by omega)
  have hd : d n 2 = n 1 := by simp [d]
  have hc : c n 2 = (n 1 + 1) * n 0 + 1 := by 
    unfold c Pi
    rw [hd, show (2 : ℕ) = 0 + 1 + 1 from rfl, prI_succ n _ _ (by omega), prI_succ n _ _ (by omega), prI_self]; ring
  have a0 := hn 0; have a1 := hn 1; have aL := hn (m + 3)
  have e1 : 5 * n (m + 3) + 8 ≤ c n 2 * (n (m + 3) + 2) + 2 * d n 2 * (n (m + 3) + 1) := by
    have : 3 ≤ c n 2 := by rw [hc]; nlinarith
    rw [hd]; nlinarith
  have hM := prI_ge_one n h0 3 (m + 3)
  have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (h0 2) (by linarith : 0 ≤ prI n 3 (m + 3)))
  unfold M at hl; linarith

theorem W_P2 : prI n 2 (m + 3) * (5 * n (m + 3) + 8) ≤ 2 * (W + 1) := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have h := W_tier2 n hn m W hW
  rw [prI_split' n 2 3 (m + 3) (by omega) (by omega), show prI n 2 3 = n 2 + 1 by
    rw [show (3 : ℕ) = 2 + 1 from rfl, prI_succ n _ _ le_rfl, prI_self]; ring]
  have hM := prI_ge_one n h0 3 (m + 3); have a2 := hn 2; have aL := hn (m + 3)
  have : 0 ≤ prI n 3 (m + 3) * (5 * n (m + 3) + 8) := by nlinarith
  nlinarith

/-- tier s of the right columns: Π = Π_{2 ≤ u < s} (n_u + 1) -/
theorem domR (s : ℕ) (h1 : 3 ≤ s) (h2 : s ≤ m + 2) : Dom (prI n 2 s - 1) (n s) 1 W := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have h := W_P2 n hn m W hW
  have hP := prI2_ge n hn s h1
  have hns := hn s; have aL := hn (m + 3)
  refine ⟨by linarith, hns, le_rfl, ?_⟩
  have e : prI n 2 s * (n s + 1) ≤ prI n 2 (m + 3) := by
    rw [← prI_succ n 2 s (by omega), prI_split' n 2 (s + 1) (m + 3) (by omega) (by omega)]
    have := prI_ge_one n h0 (s + 1) (m + 3); have := prI_ge_one n h0 2 (s + 1); nlinarith
  have : prI n 2 s * (n s + 1) * 13 ≤ prI n 2 (m + 3) * (5 * n (m + 3) + 8) :=
    mul_le_mul e (by linarith) (by norm_num) (by linarith [prI_ge_one n h0 2 (m + 3)])
  nlinarith

theorem dom1 (s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ m + 2) : Dom 1 (n s) 1 W := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hns := hn s; have aL := hn (m + 3); have a2 := hn 2
  refine ⟨le_rfl, hns, le_rfl, ?_⟩
  rcases (show s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with rfl | rfl | h3
  · obtain ⟨p, -, -, q⟩ := domL n hn m W hW 1 le_rfl (by omega)
    nlinarith
  · have h := W_tier2 n hn m W hW
    have hM := prI_ge_one n h0 3 (m + 3)
    have e : n 2 * 1 ≤ n 2 * prI n 3 (m + 3) := mul_le_mul_of_nonneg_left hM (h0 2)
    have := mul_le_mul e (by linarith : (13 : ℝ) ≤ 5 * n (m + 3) + 8) (by norm_num) (by nlinarith)
    linarith
  · obtain ⟨p, -, -, q⟩ := domR n hn m W hW s h3 h2
    nlinarith

theorem domLast : Dom (prI n 2 (m + 3) - 1) 1 (n (m + 3)) W := by
  have h := W_P2 n hn m W hW
  have hP := prI2_ge n hn (m + 3) (by omega)
  have aL := hn (m + 3)
  refine ⟨by linarith, le_rfl, aL, ?_⟩
  nlinarith

end

end EL.S98
