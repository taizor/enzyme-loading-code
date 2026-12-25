/-
  Phase 43: **closed paths, T ≥ 4**: every connected word of a closed path has value ≥ 0 for W ≥ W* (`closed_all`).

  The classes: a bounce (S98); no rise (S137); one rise at tier 0 (S139), at 1 ≤ j ≤ L - 3 (S135), at L - 2 (S91, S92) and
  at L - 1 (S88).  S137, S139, S91 and S88 are stated for the generators of the cones of letters; the value of a word is
  linear in every letter, so one letter at a time is replaced by the generators of its cone (`letter_red`).  A generator
  that is not in the list of the class has a zero block between the two levels of the class (`cover_*`).
-/
import EnzymeLoadingLean.S135
import EnzymeLoadingLean.S88Paper
import EnzymeLoadingLean.S92
import EnzymeLoadingLean.Short2C
import EnzymeLoadingLean.S137Class
import EnzymeLoadingLean.S139Special

set_option Elab.async false

namespace EL.ClosedAll
open Finset EL EL.Words EL.S88 EL.Deriv EL.Cone EL.S98 EL.S135 EL.S139 EL.PrefixKP EL.Path

/-! ### one letter as a linear variable -/

/-- Σ a_x b_y M_xy -/
noncomputable def bil (a b : ℕ → ℝ) (M : Ent) (n W : ℝ) : ℝ := ∑ x ∈ range 20, ∑ y ∈ range 20, a x * b y * ev M n W x y

theorem bil_mat (a b : ℕ → ℝ) (M : Ent) (n W : ℝ) :
    bil a b M n W = ∑ x : Fin 20, ∑ y : Fin 20, a x * b y * mat M n W x y := by
  unfold bil; rw [Finset.sum_range]; refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_range]; rfl

/-- **a letter is replaced by the generators of its cone** -/
theorem letter_red (t : ℕ) (ht : t < 3) (M : Ent) (hM : M ∈ dbOf t) (n W : ℝ) (hn : 1 ≤ n) (hW : 2 * n - 1 ≤ W) (a b : ℕ → ℝ)
    (h : ∀ g ∈ gensOf t, 0 ≤ bil a b (letterOf t g) n W) : 0 ≤ bil a b M n W := by
  obtain ⟨i, hi, rfl⟩ := mem_getD _ M hM
  have hi' : i < countOf t := by
    rw [← EL.Short.countOf_eq t ht]; have := EL.Words.cntOf_len t ht; omega
  have he : (dbOf t).getD i [] = letterOf t i := (congrFun (letterOf_eq t) i).symm
  rw [he]
  obtain ⟨l, hl, e⟩ := letter_inCone t ht i hi' n W hn hW
  rw [bil_mat, e]
  clear e
  induction l with
  | nil => simp
  | cons q l ih =>
    have ih := ih (fun q' h' => hl q' (List.mem_cons_of_mem _ h'))
    obtain ⟨h0, g, hg, hq⟩ := hl q List.mem_cons_self
    have hg' := h g hg
    rw [bil_mat, ← hq] at hg'
    have e : ∑ x : Fin 20, ∑ y : Fin 20, a x * b y * (((q :: l).map (fun q => q.1 • q.2)).sum : Mat) x y =
        q.1 * (∑ x : Fin 20, ∑ y : Fin 20, a x * b y * q.2 x y) +
          ∑ x : Fin 20, ∑ y : Fin 20, a x * b y * ((l.map (fun q => q.1 • q.2)).sum : Mat) x y := by
      simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [e]; exact add_nonneg (mul_nonneg h0 hg') ih

/-- a zero block -/
theorem bil_zero (p q : ℕ) (a b : ℕ → ℝ) (M : Ent) (n W : ℝ) (h : blkZ p q M = true) (ha : ∀ x < 20, levN x ≠ p → a x = 0)
    (hb : ∀ y < 20, levN y ≠ q → b y = 0) : bil a b M n W = 0 := by
  refine Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (fun y hy => ?_))
  by_cases h1 : levN x = p
  · by_cases h2 : levN y = q
    · rw [blk_ev M p q h n W x y h1 h2, mul_zero]
    · rw [hb y (Finset.mem_range.1 hy) h2]; ring
  · rw [ha x (Finset.mem_range.1 hx) h1]; ring

/-! ### the generators outside the lists of the classes -/

theorem cover_L1 : (gensOf 2).all (fun g => EL.S92.genL1.contains g || blkZ 1 3 (letterOf 2 g)) = true := by decide +kernel
theorem cover_L2 : (gensOf 2).all (fun g => EL.S139.lastsAll.contains g || blkZ 2 3 (letterOf 2 g)) = true := by decide +kernel
theorem cover_E : (gensOf 2).all (fun g => EL.TailCov.lastL.contains g || blkZ 2 3 (letterOf 2 g)) = true := by decide +kernel
theorem cover_R : (gensOf 1).all (fun g => EL.TailCov.riseL.contains g || blkZ 1 2 (letterOf 1 g)) = true := by decide +kernel
theorem cover_S : (gensOf 1).all (fun g => EL.S91.singles.contains g || blkZ 2 2 (letterOf 1 g)) = true := by decide +kernel
theorem cover_F : (gensOf 0).all (fun g => EL.S139D.starts.contains g || blkZ 1 2 (letterOf 0 g)) = true := by decide +kernel
theorem lens : EL.TailCov.lastL.length = 33 ∧ EL.TailCov.riseL.length = 144 ∧ EL.S91.singles.length = 28 := by decide +kernel

theorem cover_get (t : ℕ) (l : List ℕ) (p q : ℕ) (h : (gensOf t).all (fun g => l.contains g || blkZ p q (letterOf t g)) = true)
    (g : ℕ) (hg : g ∈ gensOf t) : (∃ i < l.length, l.getD i 0 = g) ∨ blkZ p q (letterOf t g) = true := by
  have := List.all_eq_true.1 h g hg
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  rcases this with h | h
  · obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
    exact Or.inl ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]; exact he⟩
  · exact Or.inr h

/-! ### rows and columns of one level -/

/-- the restriction of a row to a level -/
def on (l : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ := if levN x = l then f x else 0
theorem on_supp (l : ℕ) (f : ℕ → ℝ) : ∀ x < 20, levN x ≠ l → on l f x = 0 := fun x _ h => by simp [on, h]
/-- the final state -/
def e19 (y : ℕ) : ℝ := if y = 19 then 1 else 0
theorem e19_supp : ∀ y < 20, levN y ≠ 3 → e19 y = 0 := by
  intro y hy h; unfold e19; rw [ite_eq_right]; rintro rfl; exact h (by decide)
/-- the start state of a closed path -/
def e1 (x : ℕ) : ℝ := if x = 1 then 1 else 0
theorem e1_supp : ∀ y < 20, levN y ≠ 1 → e1 y = 0 := by
  intro y hy h; unfold e1; rw [ite_eq_right]; rintro rfl; exact h (by decide)

theorem bil_e19 (a : ℕ → ℝ) (M : Ent) (n W : ℝ) : bil a e19 M n W = ∑ x ∈ range 20, a x * ev M n W x 19 := by
  unfold bil; refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single 19 (fun y _ h => by simp [e19, h]) (fun h => absurd (by simp) h)]; simp [e19]
theorem bil_e1 (b : ℕ → ℝ) (M : Ent) (n W : ℝ) : bil e1 b M n W = ∑ y ∈ range 20, ev M n W 1 y * b y := by
  unfold bil
  rw [Finset.sum_eq_single 1 (fun x _ h => by simp [e1, h]) (fun h => absurd (by simp) h)]
  exact Finset.sum_congr rfl (fun y _ => by simp [e1]; ring)

/-- the product of two letters through a level: as a form in the second or in the first letter -/
theorem bil_swap (l : ℕ) (a b : ℕ → ℝ) (M M' : Ent) (n n' W : ℝ) :
    bil a (on l (fun y => ∑ z ∈ range 20, b z * ev M' n' W y z)) M n W =
      bil (on l (fun y => ∑ x ∈ range 20, a x * ev M n W x y)) b M' n' W := by
  unfold bil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases h : levN y = l
  · simp only [on, h, ite_true, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun x _ => by ring))
  · simp [on, h]

theorem sum_on1 (f : ℕ → ℝ) (g : ℕ → ℝ) : ∑ x ∈ range 20, on 1 f x * g x = ((List.range' 1 9).map (fun x => f x * g x)).sum := by
  rw [sum_l1 _ (fun x hx h => by rw [on_supp 1 f x hx h, zero_mul]), sum9]
  simp [on, show levN 1 = 1 by decide, show levN 2 = 1 by decide, show levN 3 = 1 by decide, show levN 4 = 1 by decide,
    show levN 5 = 1 by decide, show levN 6 = 1 by decide, show levN 7 = 1 by decide, show levN 8 = 1 by decide, show levN 9 = 1 by decide]
theorem sum_on2 (f : ℕ → ℝ) (g : ℕ → ℝ) : ∑ x ∈ range 20, on 2 f x * g x = ((List.range' 10 9).map (fun x => f x * g x)).sum := by
  rw [sum_l2 _ (fun x hx h => by rw [on_supp 2 f x hx h, zero_mul]), sum9']
  simp [on, show levN 10 = 2 by decide, show levN 11 = 2 by decide, show levN 12 = 2 by decide, show levN 13 = 2 by decide,
    show levN 14 = 2 by decide, show levN 15 = 2 by decide, show levN 16 = 2 by decide, show levN 17 = 2 by decide, show levN 18 = 2 by decide]

/-! ### the classes for all letters -/

section
variable (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (m : ℕ) (W : ℝ) (hW : WstarT (fun u => (N u : ℝ)) (m + 4) ≤ W)
include hN hW

theorem dom_t (t : ℕ) (ht : t < m + 4) : 2 * (N t : ℝ) - 1 ≤ W :=
  generator_domain (fun u => (N u : ℝ)) (fun u => Nat.one_le_cast.2 (hN u)) m W hW t (by omega)

/-- no rise (Proposition S137) -/
theorem all_S137 (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hl : ws.length = m + 2)
    (E : Ent) (hE : E ∈ TierDB.lastL) : 0 ≤ bil (on 1 (pre (fun u => (N u : ℝ)) W F ws)) e19 E (N (m + 3)) W := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  refine letter_red 2 (by norm_num) E hE _ W (hn _) (dom_t N hN m W hW _ (by omega)) _ _ (fun g hg => ?_)
  rcases cover_get 2 _ 1 3 cover_L1 g hg with ⟨i, hi, rfl⟩ | h
  · have := EL.S92.S137_class _ hn m W hW F hF ws hws hl (EL.S92.genL1.getD i 0) (by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
    unfold EL.S92.classVal1 at this
    rw [hl] at this
    rw [bil_e19, sum_on1]; exact this
  · exact (bil_zero 1 3 _ _ _ _ _ h (on_supp 1 _) e19_supp).ge

/-- one rise at L - 1 (Theorem S88) -/
theorem all_S88 (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hl : ws.length = m + 1)
    (R : Ent) (hR : R ∈ TierDB.midL) (E : Ent) (hE : E ∈ TierDB.lastL) :
    0 ≤ bil (on 2 (fun y => ∑ x ∈ range 20, on 1 (pre (fun u => (N u : ℝ)) W F ws) x * ev R (N (m + 2)) W x y)) e19 E (N (m + 3)) W := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  rw [← bil_swap]
  refine letter_red 1 (by norm_num) R hR _ W (hn _) (dom_t N hN m W hW _ (by omega)) _ _ (fun r hr => ?_)
  rcases cover_get 1 _ 1 2 cover_R r hr with ⟨i, hi, rfl⟩ | h
  swap
  · exact (bil_zero 1 2 _ _ _ _ _ h (on_supp 1 _) (on_supp 2 _)).ge
  rw [bil_swap]
  refine letter_red 2 (by norm_num) E hE _ W (hn _) (dom_t N hN m W hW _ (by omega)) _ _ (fun g hg => ?_)
  rcases cover_get 2 _ 2 3 cover_E g hg with ⟨k, hk, rfl⟩ | h
  swap
  · exact (bil_zero 2 3 _ _ _ _ _ h (on_supp 2 _) e19_supp).ge
  rw [lens.2.1] at hi; rw [lens.1] at hk
  have := EL.FF.S88_full N hN m W hW F hF ws hws hl i hi k hk
  refine le_of_le_of_eq this ?_
  rw [bil_e19, sum_on2]
  simp only [sum_on1]
  unfold EL.S82.classVal
  rw [hl]
  simp only [sum9, sum9', EL.Tails.lev2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- one rise at L - 2 (Propositions S91, S92) -/
theorem all_S91 (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hl : ws.length = m)
    (R : Ent) (hR : R ∈ TierDB.midL) (S : Ent) (hS : S ∈ TierDB.midL) (E : Ent) (hE : E ∈ TierDB.lastL) :
    0 ≤ bil (on 2 (fun z => ∑ y ∈ range 20, on 2 (fun y => ∑ x ∈ range 20, on 1 (pre (fun u => (N u : ℝ)) W F ws) x *
      ev R (N (m + 1)) W x y) y * ev S (N (m + 2)) W y z)) e19 E (N (m + 3)) W := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  rw [← bil_swap, ← bil_swap]
  refine letter_red 1 (by norm_num) R hR _ W (hn _) (dom_t N hN m W hW _ (by omega)) _ _ (fun r hr => ?_)
  rcases cover_get 1 _ 1 2 cover_R r hr with ⟨i, hi, rfl⟩ | h
  swap
  · exact (bil_zero 1 2 _ _ _ _ _ h (on_supp 1 _) (on_supp 2 _)).ge
  rw [bil_swap]
  refine letter_red 1 (by norm_num) S hS _ W (hn _) (dom_t N hN m W hW _ (by omega)) _ _ (fun s hs => ?_)
  rcases cover_get 1 _ 2 2 cover_S s hs with ⟨j, hj, rfl⟩ | h
  swap
  · exact (bil_zero 2 2 _ _ _ _ _ h (on_supp 2 _) (on_supp 2 _)).ge
  rw [bil_swap]
  refine letter_red 2 (by norm_num) E hE _ W (hn _) (dom_t N hN m W hW _ (by omega)) _ _ (fun g hg => ?_)
  rcases cover_get 2 _ 2 3 cover_E g hg with ⟨k, hk, rfl⟩ | h
  swap
  · exact (bil_zero 2 3 _ _ _ _ _ h (on_supp 2 _) e19_supp).ge
  rw [lens.2.1] at hi; rw [lens.1] at hk; rw [lens.2.2] at hj
  have := EL.S92.S91_class_complete _ hn m W hW F hF ws hws hl i j k hi hj hk
  refine le_of_le_of_eq this ?_
  rw [bil_e19, sum_on2]
  simp only [sum_on1, sum_on2]
  unfold EL.S91.classVal2
  rw [hl]
  simp only [EL.S91.rL, EL.S91.sL, EL.S91.eL, sum9, sum9', EL.Tails.lev2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

omit hN hW in
/-- the level-2 rows after a rise at tier 0 are linear in the row of the first letter -/
theorem pre2_ker (n : ℕ → ℝ) (ws : List Ent) : ∃ K : ℕ → ℕ → ℝ, ∀ F : Ent, ∀ y, lev2 y = true →
    pre2 n W F ws y = ∑ x ∈ range 20, ev F (n 0) W 1 x * on 2 (fun x => K x y) x := by
  induction ws with
  | nil =>
    refine ⟨fun x y => if x = y then 1 else 0, fun F y hy => ?_⟩
    simp only [pre2, hy, ite_true]
    have h1 : 10 ≤ y ∧ y ≤ 18 := by simpa [lev2] using hy
    have h2 : levN y = 2 := by obtain ⟨a, b⟩ := h1; interval_cases y <;> decide
    rw [Finset.sum_eq_single y (fun x _ h => by simp [on, h]) (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
    simp [on, h2]
  | cons M ws ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨fun x y => ((List.range' 10 9).map (fun z => K x z * ev M (n (ws.length + 1)) W z y)).sum, fun F y hy => ?_⟩
    rw [pre2_cons n W F M ws y hy]
    unfold nxt2
    simp only [sum9']
    rw [hK F 10 rfl, hK F 11 rfl, hK F 12 rfl, hK F 13 rfl, hK F 14 rfl, hK F 15 rfl, hK F 16 rfl, hK F 17 rfl, hK F 18 rfl]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold on; split_ifs
    · ring
    · ring

/-- one rise at tier 0 (Proposition S139) -/
theorem all_S139 (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hl : ws.length = m + 2)
    (E : Ent) (hE : E ∈ TierDB.lastL) : 0 ≤ bil (on 2 (pre2 (fun u => (N u : ℝ)) W F ws)) e19 E (N (m + 3)) W := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  obtain ⟨K, hK⟩ := pre2_ker W (fun u => (N u : ℝ)) ws
  -- the value as a form in the first letter
  have key : ∀ F : Ent, bil (on 2 (pre2 (fun u => (N u : ℝ)) W F ws)) e19 E (N (m + 3)) W =
      bil e1 (on 2 (fun x => ((List.range' 10 9).map (fun y => K x y * ev E (N (m + 3)) W y 19)).sum)) F (N 0) W := by
    intro F
    rw [bil_e19, sum_on2, bil_e1]
    simp only [sum9']
    rw [hK F 10 rfl, hK F 11 rfl, hK F 12 rfl, hK F 13 rfl, hK F 14 rfl, hK F 15 rfl, hK F 16 rfl, hK F 17 rfl, hK F 18 rfl]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold on; split_ifs
    · ring
    · ring
  rw [key]
  refine letter_red 0 (by norm_num) F hF _ W (hn _) (dom_t N hN m W hW _ (by omega)) _ _ (fun f hf => ?_)
  rcases cover_get 0 _ 1 2 cover_F f hf with ⟨i, hi, rfl⟩ | h
  swap
  · exact (bil_zero 1 2 _ _ _ _ _ h e1_supp (on_supp 2 _)).ge
  rw [← key]
  refine letter_red 2 (by norm_num) E hE _ W (hn _) (dom_t N hN m W hW _ (by omega)) _ _ (fun g hg => ?_)
  rcases cover_get 2 _ 2 3 cover_L2 g hg with ⟨k, hk, rfl⟩ | h
  swap
  · exact (bil_zero 2 3 _ _ _ _ _ h (on_supp 2 _) e19_supp).ge
  have := S139_class _ hn m W hW (EL.S139D.starts.getD i 0) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _) ws hws hl
    (lastsAll.getD k 0) (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _)
  unfold classVal0 at this
  rw [hl] at this
  rw [bil_e19, sum_on2]; exact this

/-! ### the words -/

variable (w : ℕ → ℕ) (hv : EL.S58.Valid true (m + 4) w)
include hv

omit hN hW in
theorem val_bil (l : ℕ) (hl : EL.S58.lvl true (m + 4) w (m + 3) = l) (a : ℕ → ℝ)
    (h : ∀ x < 20, levN x = l → lv true (m + 4) N W w (m + 3) x = a x) :
    EL.S58.val true (m + 4) N W w = bil (on l a) e19 (lt m w (m + 3)) (N (m + 3)) W := by
  rw [EL.S98.val_split true (m + 4) N W w (m + 3) (by omega), bil_e19]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hx := Finset.mem_range.1 hx
  have hr : rv true (m + 4) N W w (m + 3) x = ev (lt m w (m + 3)) (N (m + 3)) W x 19 := by
    simp [rv, hx, show m + 4 - (m + 3) = 1 by omega, EL.S58.prodFrom, EL.S58.tierMat, mat, lt]
  rw [hr]
  by_cases hlx : levN x = l
  · rw [h x hx hlx]; simp [on, hlx]
  · rw [lv_supp true (m + 4) N W w hv (m + 3) (by omega) x hx (by rw [hl]; exact_mod_cast hlx), on_supp l a x hx hlx]

omit hN hW in
theorem last_mem' : lt m w (m + 3) ∈ TierDB.lastL := by
  have hm := EL.S58.letAt_mem hv (show m + 3 < m + 4 by omega)
  have ht : tierType true (m + 4) (m + 3) = 2 := by simp [tierType]
  rw [ht] at hm; exact hm

omit hN hW in
/-- the level-2 rows after a rise at tier 0 -/
theorem lv_pre2 (q : ℕ) (hq : q ≤ m + 2) (hl : ∀ c, 1 ≤ c → c ≤ q + 1 → EL.S58.lvl true (m + 4) w c = 2) (y : ℕ) (hy : lev2 y = true) :
    lv true (m + 4) N W w (q + 1) y = pre2 (fun u => (N u : ℝ)) W (lt m w 0) (lst (lt m w) 1 q) y := by
  have hy20 : y < 20 := by simp [lev2] at hy; omega
  induction q generalizing y with
  | zero =>
    simp only [lst, pre2, hy, ite_true]
    simp [lv, hy20, EL.S58.prodFrom, EL.S58.tierMat, mat, EL.S58.startSt, lt]
  | succ q ih =>
    rw [lv_succ true (m + 4) N W w (q + 1) y hy20]
    have hs := fun x hx => lv_supp true (m + 4) N W w hv (q + 1) (by omega) x hx
    rw [sum_l2 _ (fun x hx h => by rw [hs x hx (by rw [hl (q + 1) (by omega) (by omega)]; exact_mod_cast h), zero_mul])]
    simp only [lst]
    rw [pre2_cons _ W _ _ _ y hy]
    simp only [nxt2, sum9', lst_len]
    have ih := fun x hx => ih (by omega) (fun c a b => hl c a (by omega)) x hx (by simp [lev2] at hx; omega)
    rw [ih 10 rfl, ih 11 rfl, ih 12 rfl, ih 13 rfl, ih 14 rfl, ih 15 rfl, ih 16 rfl, ih 17 rfl, ih 18 rfl]
    simp only [lt, Nat.add_comm 1 q]

/-- **closed paths, T = m + 4 ≥ 4**: every connected word has value ≥ 0 for W ≥ W* -/
theorem closed_all (hc : EL.S58.Connected true (m + 4) w) : 0 ≤ EL.S58.val true (m + 4) N W w := by
  by_cases hb : Bounce true (m + 4) w
  · exact S98_bounce true m N hN W w hv hc hW hb
  by_cases hd : ∃ c ≤ m + 4, ∀ x, (levN x : ℤ) ≠ EL.S58.lvl true (m + 4) w c
  · obtain ⟨c, h1, h2⟩ := hd; exact (val_dead m N W w hv c h1 h2).ge
  have lc : ∀ c, 1 ≤ c → c < m + 4 → EL.S58.lvl true (m + 4) w c = 1 ∨ EL.S58.lvl true (m + 4) w c = 2 := fun c h1 h2 => by
    rcases EL.S98.lvl_cases true m w hv hc c h1 h2 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ⟨c, h2.le, h⟩ hd
  have hF := lt_first m w hv
  have hE := last_mem' m w hv
  have hmid := fun a k (h1 : 1 ≤ a) (h2 : a + k ≤ m + 3) =>
    lst_mem (lt m w) a k (· ∈ TierDB.midL) (fun c h h' => lt_mid m w hv c (by omega) (by omega))
  have l9 : ∀ x < 20, levN x = 1 → 1 ≤ x ∧ x ≤ 9 := by decide
  have l18 : ∀ x < 20, levN x = 2 → 10 ≤ x ∧ x ≤ 18 := by decide
  by_cases h2 : ∃ c, 1 ≤ c ∧ c < m + 4 ∧ EL.S58.lvl true (m + 4) w c = 2
  swap
  · -- no rise
    have p1 : ∀ c, 1 ≤ c → c ≤ m + 2 + 1 → EL.S58.lvl true (m + 4) w c = 1 := fun c h h' =>
      (lc c h (by omega)).resolve_right (fun h'' => h2 ⟨c, h, by omega, h''⟩)
    rw [val_bil N m W w hv 1 (p1 _ (by omega) (by omega)) (pre (fun u => (N u : ℝ)) W (lt m w 0) (lst (lt m w) 1 (m + 2)))
      (fun x hx hl => lv_pre m N W w hv (m + 2) le_rfl p1 x (l9 x hx hl).1 (l9 x hx hl).2)]
    exact all_S137 N hN m W hW _ hF _ (hmid 1 (m + 2) le_rfl (by omega)) (lst_len _ _ _) _ hE
  -- the first cut at level 2
  classical
  set j := Nat.find h2 with hj
  obtain ⟨j1, j2, j3⟩ := Nat.find_spec h2
  rw [← hj] at j1 j2 j3
  have jmin : ∀ c, 1 ≤ c → c < j → EL.S58.lvl true (m + 4) w c = 1 := fun c h h' =>
    (lc c h (by omega)).resolve_right (fun h'' => Nat.find_min h2 h' ⟨h, by omega, h''⟩)
  have up : ∀ c, j ≤ c → c ≤ m + 3 → EL.S58.lvl true (m + 4) w c = 2 := by
    intro c h1
    induction c, h1 using Nat.le_induction with
    | base => intro _; exact j3
    | succ c h1 ih =>
      intro hk
      exact (lc (c + 1) (by omega) (by omega)).resolve_left (fun h => hb ⟨c, by omega, by omega, ih (by omega), h⟩)
  clear_value j
  rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ m + 1) ∨ j = m + 2 ∧ 1 ≤ m + 1 ∨ j = m + 3 by omega) with rfl | ⟨h1, h1'⟩ | ⟨rfl, -⟩ | rfl
  · -- a rise at tier 0
    rw [val_bil N m W w hv 2 (up _ (by omega) le_rfl) (pre2 (fun u => (N u : ℝ)) W (lt m w 0) (lst (lt m w) 1 (m + 2)))
      (fun x hx hl => lv_pre2 N m W w hv (m + 2) le_rfl (fun c a b => up c a (by omega)) x (lev2_of x (l18 x hx hl).1 (l18 x hx hl).2))]
    exact all_S139 N hN m W hW _ hF _ (hmid 1 (m + 2) le_rfl (by omega)) (lst_len _ _ _) _ hE
  · -- a rise at 1 ≤ j - 1 ≤ L - 3
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact S135_word m N hN W w hv hc hb hW i (by omega) (by omega) (jmin i (by omega) (by omega)) j3
  · -- a rise at L - 2
    have p1 : ∀ c, 1 ≤ c → c ≤ m + 1 → EL.S58.lvl true (m + 4) w c = 1 := fun c a b => jmin c a (by omega)
    have hR := lt_mid m w hv (m + 1) (by omega) (by omega)
    have hS := lt_mid m w hv (m + 2) (by omega) le_rfl
    refine le_of_le_of_eq (all_S91 N hN m W hW _ hF _ (hmid 1 m le_rfl (by omega)) (lst_len _ _ _) _ hR _ hS _ hE) ?_
    refine (val_bil N m W w hv 2 (up _ (by omega) le_rfl) _ (fun x hx hl => ?_)).symm
    obtain ⟨a, b⟩ := l18 x hx hl
    have h := lv_post m N W w hv m (by omega) p1 1 (by omega) (fun c a b => up c (by omega) (by omega)) x a b
    rw [show m + 2 + 1 = m + 3 by omega] at h
    rw [h]
    have hx2 : lev2 x = true := lev2_of x a b
    simp only [sum_on2, sum_on1]
    simp only [lst, post, pi0, nv, hx2, ite_true, nxt2, lst_len, sum9, sum9', lev2, show m + 1 + 0 + 1 = m + 2 by omega,
      show m + 2 + 0 = m + 2 by omega, List.length_nil]
    norm_num
    intro h; exact absurd (h a) (by omega)
  · -- a rise at L - 1
    have p1 : ∀ c, 1 ≤ c → c ≤ m + 1 + 1 → EL.S58.lvl true (m + 4) w c = 1 := fun c a b => jmin c a (by omega)
    have hR := lt_mid m w hv (m + 2) (by omega) le_rfl
    refine le_of_le_of_eq (all_S88 N hN m W hW _ hF _ (hmid 1 (m + 1) le_rfl (by omega)) (lst_len _ _ _) _ hR _ hE) ?_
    refine (val_bil N m W w hv 2 (up _ le_rfl le_rfl) _ (fun x hx hl => ?_)).symm
    obtain ⟨a, b⟩ := l18 x hx hl
    have h := lv_post m N W w hv (m + 1) (by omega) p1 0 (by omega) (fun c a b => up c (by omega) (by omega)) x a b
    rw [show m + 1 + 2 + 0 = m + 3 by omega] at h
    rw [h]
    have hx2 : lev2 x = true := lev2_of x a b
    simp only [sum_on1]
    simp only [lst, post, pi0, nv, hx2, ite_true, List.length_cons, lst_len, show m + 1 + 1 = m + 2 by omega]
end

end EL.ClosedAll
