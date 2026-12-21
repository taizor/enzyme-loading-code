/-
  Phase 21: **mirror symmetry of the class value**, and (hFF) for half of the first family.

  The mirror σ of the level-1 states exchanges e₁ ↔ e₂ (2 ↔ 3) and the K and P triples (4 ↔ 7, 5 ↔ 9, 6 ↔ 8).
  * the stored letters are closed under σ on their level-1 blocks: every middle letter M has a middle letter M' with
    M'(x, y) = M(σx, σy) for all level-1 states, and every first letter F a first letter F' with F'(1, y) = F(1, σy)
    (kernel checks of the packed polynomials; the partner indices are untrusted hints);
  * hence the prefix rows are closed under σ (`pre_mirror`): for every word there is a word of the same length with
    π'(y) = π(σy);
  * the 24 first-family tails form 12 mirror pairs (`tailMir`: the tail of q' is the tail of q permuted by σ);
  * `ff_value_mirror`: (hFF) for q at the mirrored word gives (hFF) for q' at the word: U + K + P is invariant
    (U ↦ U, K ↦ P, P ↦ K).
-/
import EnzymeLoadingLean.FFClass

namespace EL.FF
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.Support EL.S82 EL.PrefixKP

/-- the mirror of the level-1 states -/
def sg (s : Nat) : Nat := match s with
  | 2 => 3 | 3 => 2 | 4 => 7 | 7 => 4 | 5 => 9 | 9 => 5 | 6 => 8 | 8 => 6 | s => s

theorem sg_sg : ∀ s : Nat, sg (sg s) = s
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl
  | s + 10 => by simp [sg]

theorem lev1_sg : ∀ s : Nat, lev1 (sg s) = lev1 s
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl
  | s + 10 => by simp [sg]

/-! ### the letters -/

/-- M'(x, y) = M(σx, σy) on the level-1 block (packed polynomials) -/
def letMir (M M' : Ent) : Bool :=
  (List.range' 1 9).all (fun x => (List.range' 1 9).all (fun y => entryP M' x y == entryP M (sg x) (sg y)))

/-- F'(1, y) = F(1, σy) on level 1 -/
def firstMir (F F' : Ent) : Bool := (List.range' 1 9).all (fun y => entryP F' 1 y == entryP F 1 (sg y))

/-- partner of each middle letter (hint, untrusted) -/
def midMirH : List Nat := [1,0,3,2,5,4,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,536,540,544,541,545,537,546,529,534,542,547,530,532,538,548,531,533,535,539,543,549,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7]

/-- partner of each first letter (hint, untrusted) -/
def firstMirH : List Nat := [0,1,9,7,5,4,8,3,6,2,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def midMirAt (i : Nat) : Bool :=
  decide (midMirH.getD i 0 < 728) && letMir (TierDB.midL.getD i []) (TierDB.midL.getD (midMirH.getD i 0) [])

set_option maxRecDepth 100000
theorem midMir_ok0 : (List.range' 0 40).all midMirAt = true := by decide +kernel
theorem midMir_ok1 : (List.range' 40 40).all midMirAt = true := by decide +kernel
theorem midMir_ok2 : (List.range' 80 40).all midMirAt = true := by decide +kernel
theorem midMir_ok3 : (List.range' 120 40).all midMirAt = true := by decide +kernel
theorem midMir_ok4 : (List.range' 160 40).all midMirAt = true := by decide +kernel
theorem midMir_ok5 : (List.range' 200 40).all midMirAt = true := by decide +kernel
theorem midMir_ok6 : (List.range' 240 40).all midMirAt = true := by decide +kernel
theorem midMir_ok7 : (List.range' 280 40).all midMirAt = true := by decide +kernel
theorem midMir_ok8 : (List.range' 320 40).all midMirAt = true := by decide +kernel
theorem midMir_ok9 : (List.range' 360 40).all midMirAt = true := by decide +kernel
theorem midMir_ok10 : (List.range' 400 40).all midMirAt = true := by decide +kernel
theorem midMir_ok11 : (List.range' 440 40).all midMirAt = true := by decide +kernel
theorem midMir_ok12 : (List.range' 480 40).all midMirAt = true := by decide +kernel
theorem midMir_ok13 : (List.range' 520 40).all midMirAt = true := by decide +kernel
theorem midMir_ok14 : (List.range' 560 40).all midMirAt = true := by decide +kernel
theorem midMir_ok15 : (List.range' 600 40).all midMirAt = true := by decide +kernel
theorem midMir_ok16 : (List.range' 640 40).all midMirAt = true := by decide +kernel
theorem midMir_ok17 : (List.range' 680 40).all midMirAt = true := by decide +kernel
theorem midMir_ok18 : (List.range' 720 8).all midMirAt = true := by decide +kernel

theorem firstMir_ok : (List.range 79).all (fun i => decide (firstMirH.getD i 0 < 79) &&
    firstMir (TierDB.firstL.getD i []) (TierDB.firstL.getD (firstMirH.getD i 0) [])) = true := by decide +kernel

theorem midMir_all (i : Nat) (hi : i < 728) : midMirAt i = true := by
  have h : (List.range' 0 40 ++ List.range' 40 40 ++ List.range' 80 40 ++ List.range' 120 40 ++ List.range' 160 40 ++ List.range' 200 40 ++ List.range' 240 40 ++ List.range' 280 40 ++ List.range' 320 40 ++ List.range' 360 40 ++ List.range' 400 40 ++ List.range' 440 40 ++ List.range' 480 40 ++ List.range' 520 40 ++ List.range' 560 40 ++ List.range' 600 40 ++ List.range' 640 40 ++ List.range' 680 40 ++ List.range' 720 8).all midMirAt = true := by
    simp only [List.all_append, midMir_ok0, midMir_ok1, midMir_ok2, midMir_ok3, midMir_ok4, midMir_ok5, midMir_ok6, midMir_ok7, midMir_ok8, midMir_ok9, midMir_ok10, midMir_ok11, midMir_ok12, midMir_ok13, midMir_ok14, midMir_ok15, midMir_ok16, midMir_ok17, midMir_ok18, Bool.and_self]
  exact List.all_eq_true.1 h i (by simp only [List.mem_append, List.mem_range'_1]; omega)

theorem midL_len : TierDB.midL.length = 728 := by decide
theorem firstL_len : TierDB.firstL.length = 79 := by decide

theorem letMir_ev (M M' : Ent) (h : letMir M M' = true) (n W : ℝ) (x y : Nat) (hx : lev1 x = true)
    (hy : lev1 y = true) : ev M' n W x y = ev M n W (sg x) (sg y) := by
  unfold letMir at h
  simp only [lev1, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  have h1 := List.all_eq_true.1 h x (by simp only [List.mem_range'_1]; omega)
  have h2 := List.all_eq_true.1 h1 y (by simp only [List.mem_range'_1]; omega)
  simp only [beq_iff_eq] at h2
  unfold ev; rw [h2]

theorem firstMir_ev (F F' : Ent) (h : firstMir F F' = true) (n W : ℝ) (y : Nat) (hy : lev1 y = true) :
    ev F' n W 1 y = ev F n W 1 (sg y) := by
  unfold firstMir at h
  simp only [lev1, Bool.and_eq_true, decide_eq_true_eq] at hy
  have h2 := List.all_eq_true.1 h y (by simp only [List.mem_range'_1]; omega)
  simp only [beq_iff_eq] at h2
  unfold ev; rw [h2]

theorem mid_partner (M : Ent) (hM : M ∈ TierDB.midL) :
    ∃ M' ∈ TierDB.midL, letMir M M' = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hM
  have hi' : i < 728 := by rw [midL_len] at hi; exact hi
  have h := midMir_all i hi'
  simp only [midMirAt, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨TierDB.midL.getD (midMirH.getD i 0) [], ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by rw [midL_len]; exact h.1)]; exact List.getElem_mem _
  · have := h.2; rwa [List.getD_eq_getElem _ _ hi] at this

theorem first_partner (F : Ent) (hF : F ∈ TierDB.firstL) :
    ∃ F' ∈ TierDB.firstL, firstMir F F' = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hF
  have hi' : i < 79 := by rw [firstL_len] at hi; exact hi
  have h := List.all_eq_true.1 firstMir_ok i (List.mem_range.2 hi')
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨TierDB.firstL.getD (firstMirH.getD i 0) [], ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by rw [firstL_len]; exact h.1)]; exact List.getElem_mem _
  · have := h.2; rwa [List.getD_eq_getElem _ _ hi] at this

/-! ### the prefix rows -/

theorem sum9_sg (f : ℕ → ℝ) : ((List.range' 1 9).map (fun x => f (sg x))).sum = ((List.range' 1 9).map f).sum := by
  rw [sum9, sum9]; simp only [sg]; ring

/-- **the prefix rows are mirror symmetric** -/
theorem pre_mirror (n : ℕ → ℝ) (W : ℝ) (F F' : Ent) (hF : firstMir F F' = true) :
    ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) → ∃ ws' : List Ent, (∀ M ∈ ws', M ∈ TierDB.midL) ∧
      ws'.length = ws.length ∧ ∀ y, pre n W F' ws' y = pre n W F ws (sg y)
  | [], _ => ⟨[], by simp, rfl, fun y => by
      simp only [pre, lev1_sg]
      split_ifs with hy
      · exact firstMir_ev F F' hF _ _ y hy
      · rfl⟩
  | M :: ws, hws => by
    obtain ⟨ws', hws', hl, hp⟩ := pre_mirror n W F F' hF ws (fun M' hM' => hws M' (List.mem_cons_of_mem _ hM'))
    obtain ⟨M', hM', hm⟩ := mid_partner M (hws M (List.mem_cons_self))
    refine ⟨M' :: ws', ?_, by simp [hl], fun y => ?_⟩
    · intro N hN; rcases List.mem_cons.1 hN with rfl | h
      · exact hM'
      · exact hws' N h
    simp only [pre, lev1_sg, hl]
    split_ifs with hy
    · rw [← sum9_sg (fun x => pre n W F ws x * ev M (n (ws.length + 1)) W x (sg y))]
      congr 1; apply List.map_congr_left; intro x hx
      have hx1 : lev1 x = true := by
        simp only [List.mem_range'_1] at hx; simp only [lev1, Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [hp x, letMir_ev M M' hm _ W x y hx1 hy]
    · rfl

/-! ### the first-family tails -/

/-- the tail of q' is the tail of q permuted by σ -/
def tailMir (q q' : Nat) : Bool := (List.range 9).all (fun x => tailP q' x == tailP q (sg (x + 1) - 1))

theorem sg_range (x : Nat) (hx : x < 9) : 1 ≤ sg (x + 1) ∧ sg (x + 1) ≤ 9 := by
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sg]

/-- **(hFF) by the mirror**: the certified value of q at the mirrored word gives the value of q' at the word -/
theorem ff_value_mirror (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent)
    (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 1)
    (q : Nat) (hq : q < 2907) (mp ak ap : List EL.Vx.MCert) (dv dv0 : List EL.Vx.VEntry)
    (h : ffOK q mp ak ap dv dv0 = true) (q' : Nat) (hm : tailMir q q' = true)
    (t' : ℕ → ℝ) (ht' : ∀ x < 9, t' (x + 1) = kEval (tv (n (m + 2)) (n (m + 3)) W) (tailP q' x))
    (hK0 : 0 ≤ Kt (pre n W F ws) t') (hP0 : 0 ≤ Pt (pre n W F ws) t') :
    0 ≤ Ut (pre n W F ws) t' + Kt (pre n W F ws) t' + Pt (pre n W F ws) t' := by
  obtain ⟨F', hF', hFm⟩ := first_partner F hF
  -- the mirrored word: pre F' ws' y = pre F ws (σ y); then pre F ws y = pre F' ws' (σ y)
  obtain ⟨ws', hws', hl, hp⟩ := pre_mirror n W F F' hFm ws hws
  have ht : ∀ x < 9, (fun y => t' (sg y)) (x + 1) = kEval (tv (n (m + 2)) (n (m + 3)) W) (tailP q x) := by
    intro x hx
    have hr := sg_range x hx
    have h1 := ht' (sg (x + 1) - 1) (by omega)
    have h2 := List.all_eq_true.1 hm (sg (x + 1) - 1) (List.mem_range.2 (by omega))
    simp only [beq_iff_eq] at h2
    rw [show sg (x + 1) - 1 + 1 = sg (x + 1) by omega] at h1 h2
    rw [sg_sg] at h2
    simp only; rw [h1, h2]; rfl
  set π := pre n W F ws
  set π' := pre n W F' ws'
  have eU : Ut π' (fun y => t' (sg y)) = Ut π t' := by
    unfold Ut; rw [hp 1, hp 2, hp 3]
    show π 1 * t' 1 + π 3 * t' 3 + π 2 * t' 2 = _; ring
  have eK : Kt π' (fun y => t' (sg y)) = Pt π t' := by
    unfold Kt Pt; rw [hp 4, hp 5, hp 6]
    show t' 7 * π 7 + t' 9 * π 9 + t' 8 * π 8 = _; ring
  have eP : Pt π' (fun y => t' (sg y)) = Kt π t' := by
    unfold Kt Pt; rw [hp 7, hp 8, hp 9]
    show t' 4 * π 4 + t' 6 * π 6 + t' 5 * π 5 = _; ring
  have hv := ff_value n hn m W hW F' hF' ws' hws' (by rw [hl, hlen]) q hq mp ak ap dv dv0 h _ ht
    (by rw [eK]; exact hP0) (by rw [eP]; exact hK0)
  rw [eU, eK, eP] at hv; linarith

end EL.FF
