/-
  Phase 34: level-2 prefixes (closed words that rise at tier 0, Lemma S93 and Lemma S138 (b)).

  A word of the class S139 starts with a first letter whose row from f = state 1 enters level 2 (states 10..18:
  KU = 10, 11, 12; PU = 13, 14, 15; KP = 16, 17, 18, each (kt, pt, kp)), keeps level 2 on the middle tiers and leaves to
  the final state with the last letter.

  * Lemma S93 (`mid2_all`, kernel): every middle letter either has no level-2 → level-2 entry, or it is one of the 28
    single-variable letters with map d = (g, a, b) (the same hint as on level 1) and level-2 block `spec2 d s`
    (sign convention of the stored database, κ⊥ = (pt, -kt)):
      KU, PU: (κ, kp) ↦ (κ, g kp + (a, b)·κ⊥);
      shape 0 (C0): KP (κ, kp) ↦ (-κ, (W - g) kp - (a, b)·κ⊥);  shape 2 (FC): KP from KU, (-κ, -(g kp + (a, b)·κ⊥) + W kt);
      shape 1 (C1): KP from PU, (κ, g kp + (a, b)·κ⊥ + W pt);  shape 3 (X, uT): no KP.
  * Reduction: the leads κ_KU, κ_PU never change and both kp of KU, PU have the form G kp(0) + κ⊥·w with one affine
    map y ↦ G y + w, the composition of the U maps y ↦ g y + (a, b) of the letters (the same maps as on level 1).  No
    ratio of the start is needed (v2.31 uses the exact ratio of the start rows, a rational function for some starts).
  * Lemma S138 (b) in this form (`lev2_inv`): |G| F₀(±u) + u·w ≤ F_t(u) for every u, with the sided bounds F_t of
    X_t, Z_t (`EL.S64.Fs`); the step is one letter-ray inequality per map (`letter_sided`: the S64 bounds with F_t in
    place of h_t, then `prem_sided_step`).
-/
import EnzymeLoadingLean.PrefixKP
import EnzymeLoadingLean.Sided

namespace EL.S139
open EL EL.S88 EL.Deriv EL.Letters EL.PrefixKP EL.Support EL.Cones EL.S64 EL.Path

/-! ### the level-2 block of a middle letter (Lemma S93) -/

def lev2 (s : Nat) : Bool := 10 ≤ s && s ≤ 18
def lev22Zero (M : Ent) : Bool := M.all (fun e => !(lev2 e.1 && lev2 e.2.1))

/-- the U part of the level-2 block, common to every shape: KU and PU -/
def spec2U (d : LData) : List (Nat × Nat × Poly) :=
  [(10, 10, cst 1), (11, 11, cst 1), (12, 12, gP d), (11, 12, aP d), (10, 12, pneg (bP d)),
   (13, 13, cst 1), (14, 14, cst 1), (15, 15, gP d), (14, 15, aP d), (13, 15, pneg (bP d))]

/-- the expected level-2 block of a letter of map d and shape s -/
def spec2 (d : LData) : Nat → List (Nat × Nat × Poly)
  | 0 => spec2U d ++ [(16, 16, cst (-1)), (17, 17, cst (-1)), (18, 18, Wp ++ pneg (gP d)), (17, 18, pneg (aP d)),
          (16, 18, bP d)]
  | 1 => spec2U d ++ [(13, 16, cst 1), (14, 17, cst 1), (13, 18, pneg (bP d)), (14, 18, Wp ++ aP d), (15, 18, gP d)]
  | 2 => spec2U d ++ [(10, 16, cst (-1)), (11, 17, cst (-1)), (10, 18, Wp ++ bP d), (11, 18, pneg (aP d)),
          (12, 18, pneg (gP d))]
  | _ => spec2U d

def pairs2 : List (Nat × Nat) := (List.range' 10 9).flatMap (fun x => (List.range' 10 9).map (fun y => (x, y)))

def blockIs2 (M : Ent) (sp : List (Nat × Nat × Poly)) : Bool :=
  pairs2.all (fun q => match sp.find? (fun e => e.1 == q.1 && e.2.1 == q.2) with
    | some e => same (entryP M q.1 q.2) e.2.2
    | none => isZ (entryP M q.1 q.2))

def mid2OK1 (i : Nat) : Bool :=
  let M := TierDB.midL.getD i []
  match midHint.lookup i with
  | some q => decide (q.2 < 4) && letterOK (dOf q.1) && blockIs2 M (spec2 (dOf q.1) q.2)
  | none => lev22Zero M

set_option maxRecDepth 100000 in
theorem mid2_all : (List.range 728).all mid2OK1 = true := by decide +kernel

theorem lookup2_sound (M : Ent) (sp : List (Nat × Nat × Poly)) (h : blockIs2 M sp = true) (n W : ℝ) (x y : Nat)
    (hq : (x, y) ∈ pairs2) : ev M n W x y = Poly.eval (xs n W) (lookupP sp x y) := by
  have := List.all_eq_true.1 h (x, y) hq
  simp only at this
  unfold lookupP ev
  cases hf : sp.find? (fun e => e.1 == x && e.2.1 == y) with
  | none => rw [hf] at this; simp only at this; rw [isZ_sound _ _ this]; simp [Poly.eval]
  | some e => rw [hf] at this; simp only at this; exact same_sound _ _ _ this

theorem mem_pairs2 (x y : Nat) (hx : lev2 x = true) (hy : lev2 y = true) : (x, y) ∈ pairs2 := by
  simp only [lev2, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  simp only [pairs2, List.mem_flatMap, List.mem_map, List.mem_range'_1]
  exact ⟨x, ⟨hx.1, by omega⟩, y, ⟨hy.1, by omega⟩, rfl⟩

theorem ev_zero_lev22 (M : Ent) (h : lev22Zero M = true) (n W : ℝ) (x y : Nat) (hx : lev2 x = true)
    (hy : lev2 y = true) : ev M n W x y = 0 := by
  apply ev_zero_of; intro e he h1 h2
  have := List.all_eq_true.1 h e he
  rw [h1, h2, hx, hy] at this; simp at this

/-- the level-2 block of a letter of map d and shape s -/
noncomputable def E2mat (d : LData) (s : Nat) (n W : ℝ) (x y : Nat) : ℝ := Poly.eval (xs n W) (lookupP (spec2 d s) x y)

/-! ### the level-2 prefix row -/

/-- the next level-2 row -/
noncomputable def nxt2 (E : ℕ → ℕ → ℝ) (π : ℕ → ℝ) (y : ℕ) : ℝ := ((List.range' 10 9).map (fun x => π x * E x y)).sum

theorem sum9' (f : ℕ → ℝ) : ((List.range' 10 9).map f).sum =
    f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 := by
  simp [List.range', List.sum_cons]; ring

/-- the level-2 row of the prefix: first letter F (row of f = state 1), middle letters ws (from the last tier back) -/
noncomputable def pre2 (n : ℕ → ℝ) (W : ℝ) (F : Ent) : List Ent → ℕ → ℝ
  | [] => fun y => if lev2 y then ev F (n 0) W 1 y else 0
  | M :: ws => fun y => if lev2 y then nxt2 (ev M (n (ws.length + 1)) W) (pre2 n W F ws) y else 0

theorem pre2_cons (n : ℕ → ℝ) (W : ℝ) (F M : Ent) (ws : List Ent) (y : Nat) (hy : lev2 y = true) :
    pre2 n W F (M :: ws) y = nxt2 (ev M (n (ws.length + 1)) W) (pre2 n W F ws) y := by
  simp [pre2, hy]

theorem lev2_of (y : Nat) (h1 : 10 ≤ y) (h2 : y ≤ 18) : lev2 y = true := by simp [lev2]; omega

theorem nxt2_congr (E E' : ℕ → ℕ → ℝ) (π : ℕ → ℝ) (y : ℕ) (h : ∀ x, lev2 x = true → E x y = E' x y) :
    nxt2 E π y = nxt2 E' π y := by
  unfold nxt2; simp only [sum9']
  rw [h 10 (by rfl), h 11 (by rfl), h 12 (by rfl), h 13 (by rfl), h 14 (by rfl), h 15 (by rfl), h 16 (by rfl),
    h 17 (by rfl), h 18 (by rfl)]

/-- the U part of a matched letter: KU and PU leads kept, kp ↦ g kp + (a, b)·κ⊥ -/
theorem nxt2_U (d : LData) (s : Nat) (n W : ℝ) (π : ℕ → ℝ) :
    nxt2 (E2mat d s n W) π 10 = π 10 ∧ nxt2 (E2mat d s n W) π 11 = π 11 ∧
    nxt2 (E2mat d s n W) π 12 = gR d n * π 12 + (π 11 * (vR d n).1 - π 10 * (vR d n).2) ∧
    nxt2 (E2mat d s n W) π 13 = π 13 ∧ nxt2 (E2mat d s n W) π 14 = π 14 ∧
    nxt2 (E2mat d s n W) π 15 = gR d n * π 15 + (π 14 * (vR d n).1 - π 13 * (vR d n).2) := by
  unfold nxt2; simp only [sum9']
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with rfl | rfl | rfl | hs
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp [E2mat, lookupP, spec2, spec2U, Poly.eval_append, eval_pneg, eval_cst, eval_Wp, eval_gP, eval_aP,
        eval_bP, Poly.eval] <;> ring)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp [E2mat, lookupP, spec2, spec2U, Poly.eval_append, eval_pneg, eval_cst, eval_Wp, eval_gP, eval_aP,
        eval_bP, Poly.eval] <;> ring)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp [E2mat, lookupP, spec2, spec2U, Poly.eval_append, eval_pneg, eval_cst, eval_Wp, eval_gP, eval_aP,
        eval_bP, Poly.eval] <;> ring)
  · obtain ⟨k, rfl⟩ : ∃ k, s = k + 3 := ⟨s - 3, by omega⟩
    have e : spec2 d (k + 3) = spec2U d := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp [E2mat, lookupP, e, spec2U, eval_pneg, eval_cst, eval_gP, eval_aP, eval_bP, Poly.eval] <;> ring)

/-! ### the sided bound of a letter (Lemma S138 (b), one letter-ray inequality per map) -/

theorem Fs_nonneg (par : Bool) (X Z : ℝ) (hZ : 1 ≤ Z) (hXZ : 1 ≤ X - Z) (u : Row) : 0 ≤ Fs par X Z u := by
  have key : ∀ v : Row, 0 ≤ FsE X Z v := by
    intro v; unfold FsE
    split_ifs <;> (try simp only [max_def]) <;> (try split_ifs) <;> nlinarith
  cases par <;> simp only [Fs] <;> exact key _

theorem Fs_Mx (par : Bool) (X Z : ℝ) (hZ : 1 ≤ Z) (hXZ : 1 ≤ X - Z) (u : Row) : Mx u ≤ Fs par X Z (-u) := by
  have key : ∀ v : Row, Mx v ≤ FsE X Z v ∧ Mx v ≤ FsE X Z (-v) := by
    intro v; obtain ⟨v1, v2⟩ := v
    simp only [Mx, FsE, Prod.fst_neg, Prod.snd_neg]
    constructor <;> split_ifs <;> simp only [max_def, abs_eq_max_neg] <;> split_ifs <;> nlinarith
  cases par
  · exact (key u).2
  · simp only [Fs, if_true, neg_neg]; exact (key u).1

/-- **one letter of map d with letterOK**: |g| F_t(±u) + u·v ≤ F_{t+1}(u) (sign of g), every u -/
theorem letter_sided (d : LData) (hd : letterOK d = true) (par : Bool) (X Z x : ℝ) (hx : 1 ≤ x) (hZ : 1 ≤ Z)
    (hXZ : 1 ≤ X - Z) (X' Z' : ℝ) (hX' : X' = (x + 1) * X + (if par then x else 0))
    (hZ' : Z' = (x + 1) * Z + (if par then 0 else x)) (u : Row) :
    |gR d x| * Fs (!par) X Z (if 0 ≤ gR d x then u else -u) + ip u (vR d x) ≤ Fs par X' Z' u := by
  obtain ⟨s1, s2⟩ := prem_sided_step (fun _ => x) (fun _ => hx) par X Z x hx hZ hXZ X' Z' hX' hZ'
  have h1 := s1 u
  have h2 := s2 u
  have ha := Fs_nonneg (!par) X Z hZ hXZ u
  have hb := Fs_Mx (!par) X Z hZ hXZ u
  simp only [letterOK, Bool.or_eq_true, Bool.and_eq_true] at hd
  rcases hd with hpos | ⟨hneg, -⟩
  · obtain ⟨g0, g1, hv⟩ := posOK_sound d hpos x hx
    have hv' := hv u; rw [ip_comm] at hv'
    rw [if_pos g0, abs_of_nonneg g0]
    nlinarith [mul_le_mul_of_nonneg_right g1 ha]
  · obtain ⟨g0, g1, hv⟩ := negOK_sound d hneg x hx
    have hv' := hv u; rw [ip_comm] at hv'
    have hm : 0 ≤ Mx u := Mx_nonneg u
    rcases eq_or_lt_of_le g0 with h | h
    · rw [h, abs_zero, zero_mul, zero_add]; rw [h] at hv'
      nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ x + 1)]
    · rw [if_neg (not_le.2 h), abs_of_neg h]
      nlinarith [mul_le_mul_of_nonneg_left hb g1]

/-! ### the prefix invariant -/

/-- the sided invariant of an affine map y ↦ G y + w at the tier t (start bound F₀ = F of X₀ = n₀ + 1, Z₀ = n₀) -/
def SInv (n : ℕ → ℝ) (t : ℕ) (G : ℝ) (w : Row) : Prop :=
  ∀ u, |G| * Fs false (n 0 + 1) (n 0) (if 0 ≤ G then u else -u) + ip u w ≤
    Fs (decide (Odd t)) (XT n t) (ZT n t) u

/-- the alive form of a level-2 row: leads of KU and PU kept, both kp of the form G kp(0) + κ⊥·w -/
def Alive2 (π0 π : ℕ → ℝ) (G : ℝ) (w : Row) : Prop :=
  π 10 = π0 10 ∧ π 11 = π0 11 ∧ π 13 = π0 13 ∧ π 14 = π0 14 ∧
    π 12 = G * π0 12 + (π0 11 * w.1 - π0 10 * w.2) ∧ π 15 = G * π0 15 + (π0 14 * w.1 - π0 13 * w.2)

theorem SInv_step (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (G : ℝ) (w : Row) (h : SInv n t G w) (d : LData)
    (hd : letterOK d = true) :
    SInv n (t + 1) (gR d (n (t + 1)) * G) (gR d (n (t + 1)) • w + vR d (n (t + 1))) := by
  intro u
  set g := gR d (n (t + 1))
  obtain ⟨hZ, hXZ⟩ := XZ_inv n hn t
  have hpar : decide (Odd t) = !decide (Odd (t + 1)) := by
    rcases Nat.even_or_odd t with h | h
    · simp [Nat.not_odd_iff_even.2 h, h.add_one]
    · simp [h, Nat.not_odd_iff_even.2 h.add_one]
  have hX' : XT n (t + 1) = (n (t + 1) + 1) * XT n t + (if decide (Odd (t + 1)) then n (t + 1) else 0) := by
    rw [XT_succ]; simp
  have hZ' : ZT n (t + 1) = (n (t + 1) + 1) * ZT n t + (if decide (Odd (t + 1)) then 0 else n (t + 1)) := by
    rw [ZT_succ]
    by_cases h : Odd (t + 1)
    · simp [h, Nat.not_even_iff_odd.2 h]
    · simp [h, Nat.not_odd_iff_even.1 h]
  have hl := letter_sided d hd (decide (Odd (t + 1))) (XT n t) (ZT n t) (n (t + 1)) (hn _) hZ hXZ _ _ hX' hZ' u
  rw [← hpar] at hl
  set u' : Row := if 0 ≤ g then u else -u with hu'
  have hI := h u'
  -- the bookkeeping of the signs
  have hip : ip u (g • w + vR d (n (t + 1))) = g * ip u w + ip u (vR d (n (t + 1))) := by
    simp only [ip, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
  have e1 : |g| * ip u' w = g * ip u w := by
    rcases le_or_gt 0 g with hg | hg
    · simp only [hu', if_pos hg, abs_of_nonneg hg]
    · simp only [hu', if_neg (not_le.2 hg), abs_of_neg hg, ip, Prod.fst_neg, Prod.snd_neg]; ring
  have e2 : |g * G| * Fs false (n 0 + 1) (n 0) (if 0 ≤ g * G then u else -u) =
      |g| * (|G| * Fs false (n 0 + 1) (n 0) (if 0 ≤ G then u' else -u')) := by
    rw [abs_mul]
    rcases lt_trichotomy g 0 with hg | hg | hg
    · rcases lt_trichotomy G 0 with hG | hG | hG
      · have : 0 ≤ g * G := by nlinarith
        simp only [hu', if_neg (not_le.2 hg), if_neg (not_le.2 hG), if_pos this, neg_neg]; ring
      · simp [hG]
      · have : ¬ 0 ≤ g * G := by nlinarith
        simp only [hu', if_neg (not_le.2 hg), if_pos hG.le, if_neg this]; ring
    · simp [hg]
    · rcases lt_trichotomy G 0 with hG | hG | hG
      · have : ¬ 0 ≤ g * G := by nlinarith
        simp only [hu', if_pos hg.le, if_neg (not_le.2 hG), if_neg this]; ring
      · simp [hG]
      · have : 0 ≤ g * G := by nlinarith
        simp only [hu', if_pos hg.le, if_pos hG.le, if_pos this]; ring
  have key : |g * G| * Fs false (n 0 + 1) (n 0) (if 0 ≤ g * G then u else -u) + ip u (g • w + vR d (n (t + 1))) =
      |g| * (|G| * Fs false (n 0 + 1) (n 0) (if 0 ≤ G then u' else -u') + ip u' w) + ip u (vR d (n (t + 1))) := by
    rw [hip, e2, mul_add, e1]; ring
  rw [key]
  have := mul_le_mul_of_nonneg_left hI (abs_nonneg g)
  linarith

/-- **the level-2 prefix (Lemma S93, Lemma S138 (b))**: the row is zero, or alive with one affine map y ↦ G y + w
satisfying the sided invariant at the tier of the prefix -/
theorem lev2_inv (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (W : ℝ) (F : Ent) :
    ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) →
      (∀ y, lev2 y = true → pre2 n W F ws y = 0) ∨
        ∃ G : ℝ, ∃ w : Row, Alive2 (pre2 n W F []) (pre2 n W F ws) G w ∧ SInv n ws.length G w
  | [], _ => by
    right; refine ⟨1, (0, 0), ?_, ?_⟩
    · simp [Alive2]
    · intro u
      obtain ⟨-, hX, hZ⟩ := XZ_init n
      have : decide (Odd 0) = false := by decide
      simp [this, hX, hZ, ip]
  | M :: ws, hws => by
    have ih := lev2_inv n hn W F ws (fun M' hM' => hws M' (List.mem_cons_of_mem _ hM'))
    obtain ⟨i, hi, rfl⟩ := mem_getD _ M (hws M List.mem_cons_self)
    rw [midL_len] at hi
    have hm := List.all_eq_true.1 mid2_all i (List.mem_range.2 hi)
    simp only [mid2OK1] at hm
    set x := n (ws.length + 1)
    have hlen : (TierDB.midL.getD i [] :: ws).length = ws.length + 1 := rfl
    cases hq : midHint.lookup i with
    | none =>
      rw [hq] at hm
      left; intro y hy
      rw [pre2_cons n W F _ ws y hy]
      have hz : ∀ s, lev2 s = true → ev (TierDB.midL.getD i []) x W s y = 0 :=
        fun s hs => ev_zero_lev22 _ hm x W s y hs hy
      unfold nxt2; simp only [sum9']
      rw [hz 10 rfl, hz 11 rfl, hz 12 rfl, hz 13 rfl, hz 14 rfl, hz 15 rfl, hz 16 rfl, hz 17 rfl, hz 18 rfl]; ring
    | some q =>
      rw [hq] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨⟨hs, hok⟩, hb⟩ := hm
      have hE : ∀ y, lev2 y = true → nxt2 (ev (TierDB.midL.getD i []) x W) (pre2 n W F ws) y =
          nxt2 (E2mat (dOf q.1) q.2 x W) (pre2 n W F ws) y :=
        fun y hy => nxt2_congr _ _ _ y (fun x' hx' => lookup2_sound _ _ hb x W x' y (mem_pairs2 x' y hx' hy))
      rcases ih with hz | ⟨G, w, ⟨a1, a2, a3, a4, a5, a6⟩, hS⟩
      · left; intro y hy
        rw [pre2_cons n W F _ ws y hy, hE y hy]
        unfold nxt2; simp only [sum9']
        rw [hz 10 (by rfl), hz 11 (by rfl), hz 12 (by rfl), hz 13 (by rfl), hz 14 (by rfl), hz 15 (by rfl),
          hz 16 (by rfl), hz 17 (by rfl), hz 18 (by rfl)]; ring
      · right
        refine ⟨gR (dOf q.1) x * G, gR (dOf q.1) x • w + vR (dOf q.1) x, ?_, ?_⟩
        · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := nxt2_U (dOf q.1) q.2 x W (pre2 n W F ws)
          unfold Alive2
          rw [pre2_cons n W F _ ws 10 rfl, pre2_cons n W F _ ws 11 rfl, pre2_cons n W F _ ws 12 rfl,
            pre2_cons n W F _ ws 13 rfl, pre2_cons n W F _ ws 14 rfl, pre2_cons n W F _ ws 15 rfl,
            hE 10 rfl, hE 11 rfl, hE 12 rfl, hE 13 rfl, hE 14 rfl, hE 15 rfl, b1, b2, b3, b4, b5, b6,
            a1, a2, a3, a4, a5, a6]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          refine ⟨trivial, trivial, trivial, trivial, by ring, by ring⟩
        · rw [hlen]; exact SInv_step n hn ws.length G w hS (dOf q.1) hok

end EL.S139
