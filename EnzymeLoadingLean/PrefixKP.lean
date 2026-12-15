/-
  Phase 09 (A2, B1-B4): the single-variable prefixes of the class S88 (rise at L - 1) at the cut L - 2, from the stored
  letters, and the K / P terms of every such prefix.

  * Classification of the stored letters on level 1 (kernel, `mid_all`, `first_all`): every middle letter either has no
    entry between level-1 states, or it is one of the 28 single-variable letters, with U block (1, a, b; 0, g, 0; 0, 0, g)
    of one of the 37 maps (dataMatch) and K / P blocks of one of four shapes relative to that map:
      shape 0 (C0, carriers): K block (c, d₁, d₂) ↦ (-c, (W - g) d₁ - a c, (W - g) d₂ - b c), the same P block; no U → K, P;
                              and g ≤ n - 1, |a|, |b| ≤ n;
      shape 1 (C1): the K part becomes f (1, W + a + g y₁, b + g y₂) = f (1, (W, 0) + y'), no P, no K → K;
      shape 2 (FC): the P part becomes f (1, a + g y₁, W + b + g y₂) = f (1, y₁', W + y₂'), no K;
      shape 3 (X, uT): no K, no P.
    Every first letter's row from f into level 1 is zero (multi-column letters) or one of: U only (1, p), U with a K part
    (1, (W, 0) + p), U with a P part (1, p₁, W + p₂) (p one of the nine points of H₀), u_K (K part (0, 1, 0), f = 0),
    u_P (P part (0, 0, 1), f = 0).  The hints (letter → map, shape) are untrusted; the kernel checks every entry.
  * `pre`: the prefix row on level 1 (sum over the state paths that stay on level 1) of a first letter and middle letters
    (listed from the last tier back, as `EL.Deriv.rowR`).
  * `prefix_inv`: by induction on the prefix, f ∈ {0, 1}; for f = 1 the U ratio y = (π₂, π₃) satisfies
    |y_i| ≤ 2 Π_t - 2 (box bound, Π_t = PiT); the K triple (π₄, π₅, π₆) and the mirrored P triple (π₇, π₉, π₈) are good
    in the sense of `EL.KPStep.Good`, with the moves read from the letters (carrier, entry, kill); f = 0 prefixes are
    dormant (no ratio is formed).
  * `prefix_K`, `prefix_P`: the K term s_c π₄ + k₁ π₅ + k₂ π₆ and the P term p π₇ + q₁ π₈ + q₂ π₉ are ≥ 0 when
    k₁ ≥ 0 and E - |s_c| ≥ 0 (resp. for the mirrored row (p, q₂, q₁)), with m = 2 Π_t - 2 and W ≥ 2 Π_t - 3.
-/
import EnzymeLoadingLean.KPStep
import EnzymeLoadingLean.Derivation
import EnzymeLoadingLean.BothParities

namespace EL.PrefixKP
open EL EL.S88 EL.Deriv EL.Letters EL.KPStep EL.Support

/-! ### shapes -/

def Wp : Poly := [(1, [0, 1])]
def gP (d : LData) : Poly := aff d.gc d.gn
def aP (d : LData) : Poly := aff d.ac d.an
def bP (d : LData) : Poly := aff d.bc d.bn

/-- the expected entries in the K / P region of a letter of shape s for the map d -/
def spec (d : LData) : Nat → List (Nat × Nat × Poly)
  | 0 => [(4, 4, cst (-1)), (4, 5, pneg (aP d)), (4, 6, pneg (bP d)), (5, 5, Wp ++ pneg (gP d)), (6, 6, Wp ++ pneg (gP d)),
          (7, 7, cst (-1)), (7, 8, pneg (aP d)), (7, 9, pneg (bP d)), (8, 8, Wp ++ pneg (gP d)), (9, 9, Wp ++ pneg (gP d))]
  | 1 => [(1, 4, cst 1), (1, 5, Wp ++ aP d), (1, 6, bP d), (2, 5, gP d), (3, 6, gP d)]
  | 2 => [(1, 7, cst 1), (1, 8, aP d), (1, 9, Wp ++ bP d), (2, 8, gP d), (3, 9, gP d)]
  | _ => []

/-- level-1 pairs with a K or P state -/
def pairsR : List (Nat × Nat) :=
  ((List.range' 1 9).flatMap (fun x => (List.range' 1 9).map (fun y => (x, y)))).filter (fun q => 4 ≤ q.1 || 4 ≤ q.2)

def lookupP (sp : List (Nat × Nat × Poly)) (x y : Nat) : Poly :=
  match sp.find? (fun e => e.1 == x && e.2.1 == y) with
  | some e => e.2.2
  | none => []

def blockIs (M : Ent) (sp : List (Nat × Nat × Poly)) : Bool :=
  pairsR.all (fun q => match sp.find? (fun e => e.1 == q.1 && e.2.1 == q.2) with
    | some e => same (entryP M q.1 q.2) e.2.2
    | none => isZ (entryP M q.1 q.2))

def lev1 (s : Nat) : Bool := 1 ≤ s && s ≤ 9
def lev11Zero (M : Ent) : Bool := M.all (fun e => !(lev1 e.1 && lev1 e.2.1))

/-- g ≤ n - 1 and |a|, |b| ≤ n for every n ≥ 1 -/
def carrierOK (d : LData) : Bool :=
  nn1 (-1 - d.gc) (1 - d.gn) && nn1 (-d.ac) (1 - d.an) && nn1 d.ac (1 + d.an) && nn1 (-d.bc) (1 - d.bn) &&
    nn1 d.bc (1 + d.bn)

/-- box step: (|g| ≤ n + 1 and |a|, |b| ≤ n) or (|g| ≤ n and |a|, |b| ≤ n + 1), every n ≥ 1 -/
def boxOK (d : LData) : Bool :=
  (nn1 (1 - d.gc) (1 - d.gn) && nn1 (1 + d.gc) (1 + d.gn) && nn1 (-d.ac) (1 - d.an) && nn1 d.ac (1 + d.an) &&
    nn1 (-d.bc) (1 - d.bn) && nn1 d.bc (1 + d.bn)) ||
  (nn1 (-d.gc) (1 - d.gn) && nn1 d.gc (1 + d.gn) && nn1 (1 - d.ac) (1 - d.an) && nn1 (1 + d.ac) (1 + d.an) &&
    nn1 (1 - d.bc) (1 - d.bn) && nn1 (1 + d.bc) (1 + d.bn))

/-- hints (untrusted): middle letter index → (map index, shape), from `#eval` of a search -/
def midHint : List (Nat × Nat × Nat) := [(0, 2, 0), (1, 5, 0), (2, 6, 0), (3, 7, 0), (4, 3, 0), (5, 1, 0), (6, 0, 0),
  (529, 25, 2), (530, 23, 2), (531, 18, 2), (532, 21, 2), (533, 24, 2), (534, 19, 2), (535, 20, 2), (536, 15, 1),
  (537, 12, 1), (538, 30, 3), (539, 33, 3), (540, 11, 1), (541, 10, 1), (542, 28, 3), (543, 29, 3), (544, 9, 1),
  (545, 16, 1), (546, 14, 1), (547, 34, 3), (548, 32, 3), (549, 27, 3)]

def dflt : LData := ⟨0, 0, 0, 0, 0, 0⟩
def dOf (i : Nat) : LData := letterData.getD i dflt

def midOK1 (i : Nat) : Bool :=
  let M := TierDB.midL.getD i []
  match midHint.lookup i with
  | some q => decide (q.1 < 37) && decide (q.2 < 4) && dataMatch M (dOf q.1) && blockIs M (spec (dOf q.1) q.2) &&
      boxOK (dOf q.1) && (q.2 != 0 || carrierOK (dOf q.1))
  | none => lev11Zero M

theorem mid_all : (List.range 728).all midOK1 = true := by decide +kernel
theorem midL_len : TierDB.midL.length = 728 := by decide +kernel

/-! ### first letters -/

/-- the expected row of a first letter from f into level 1: shapes 0, 1, 2 with the point (p₁, p₂), 3 = u_K, 4 = u_P,
5 = zero -/
def fspec (p1 p2 : Poly) : Nat → List (Nat × Poly)
  | 0 => [(1, cst 1), (2, p1), (3, p2)]
  | 1 => [(1, cst 1), (2, p1), (3, p2), (4, cst 1), (5, Wp ++ p1), (6, p2)]
  | 2 => [(1, cst 1), (2, p1), (3, p2), (7, cst 1), (8, p1), (9, Wp ++ p2)]
  | 3 => [(5, cst 1)]
  | 4 => [(9, cst 1)]
  | _ => []

def flook (sp : List (Nat × Poly)) (y : Nat) : Poly :=
  match sp.find? (fun e => e.1 == y) with
  | some e => e.2
  | none => []

def rowIs (F : Ent) (sp : List (Nat × Poly)) : Bool :=
  (List.range' 1 9).all (fun y => match sp.find? (fun e => e.1 == y) with
    | some e => same (entryP F 1 y) e.2
    | none => isZ (entryP F 1 y))

/-- hints (untrusted): first letter index → (shape, point index) -/
def firstHint : List (Nat × Nat) := [(5, 0), (0, 0), (2, 4), (2, 8), (2, 6), (1, 5), (0, 1), (1, 7), (0, 2), (1, 3), (4, 0)] ++
  List.replicate 28 (5, 0) ++ [(3, 0)] ++ List.replicate 39 (5, 0)

def pt (i : Nat) : Poly × Poly := ptsP.getD i ([], [])

def firstOK1 (i : Nat) : Bool :=
  let F := TierDB.firstL.getD i []
  let q := firstHint.getD i (9, 9)
  decide (q.1 < 6) && decide (q.2 < 9) && rowIs F (fspec (pt q.2).1 (pt q.2).2 q.1)

set_option maxRecDepth 20000 in
theorem first_all : (List.range 79).all firstOK1 = true ∧ TierDB.firstL.length = 79 ∧ firstHint.length = 79 := by
  decide +kernel

/-! ### soundness of the checks -/

theorem lookup_sound (M : Ent) (sp : List (Nat × Nat × Poly)) (h : blockIs M sp = true) (n W : ℝ) (x y : Nat)
    (hq : (x, y) ∈ pairsR) : ev M n W x y = Poly.eval (xs n W) (lookupP sp x y) := by
  have := List.all_eq_true.1 h (x, y) hq
  simp only at this
  unfold lookupP ev
  cases hf : sp.find? (fun e => e.1 == x && e.2.1 == y) with
  | none => rw [hf] at this; simp only at this; rw [isZ_sound _ _ this]; simp [Poly.eval]
  | some e => rw [hf] at this; simp only at this; exact same_sound _ _ _ this

theorem row_sound (F : Ent) (sp : List (Nat × Poly)) (h : rowIs F sp = true) (n W : ℝ) (y : Nat) (h1 : 1 ≤ y)
    (h9 : y ≤ 9) : ev F n W 1 y = Poly.eval (xs n W) (flook sp y) := by
  have := List.all_eq_true.1 h y (List.mem_range'_1.2 ⟨h1, by omega⟩)
  try simp only at this
  unfold flook ev
  cases hf : sp.find? (fun e => e.1 == y) with
  | none => rw [hf] at this; simp only at this; rw [isZ_sound _ _ this]; simp [Poly.eval]
  | some e => rw [hf] at this; simp only at this; exact same_sound _ _ _ this

theorem ev_zero_lev11 (M : Ent) (h : lev11Zero M = true) (n W : ℝ) (x y : Nat) (hx : lev1 x = true) (hy : lev1 y = true) :
    ev M n W x y = 0 := by
  apply ev_zero_of; intro e he h1 h2
  have := List.all_eq_true.1 h e he
  rw [h1, h2, hx, hy] at this; simp at this

/-- the full U block of a matched letter -/
theorem dm_sound (M : Ent) (d : LData) (h : dataMatch M d = true) (n W : ℝ) :
    ev M n W 1 1 = 1 ∧ ev M n W 2 1 = 0 ∧ ev M n W 3 1 = 0 ∧ ev M n W 2 3 = 0 ∧ ev M n W 3 2 = 0 ∧
    ev M n W 2 2 = gR d n ∧ ev M n W 3 3 = gR d n ∧ ev M n W 1 2 = (vR d n).1 ∧ ev M n W 1 3 = (vR d n).2 := by
  simp only [dataMatch, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h11, h21⟩, h31⟩, h23⟩, h32⟩, h22⟩, h33⟩, h12⟩, h13⟩ := h
  have e11 := same_sound (xs n W) _ _ h11; have e22 := same_sound (xs n W) _ _ h22
  have e33 := same_sound (xs n W) _ _ h33; have e12 := same_sound (xs n W) _ _ h12
  have e13 := same_sound (xs n W) _ _ h13
  rw [eval_cst] at e11; rw [eval_aff] at e22 e33 e12 e13
  unfold ev
  refine ⟨by rw [e11]; simp, isZ_sound _ _ h21, isZ_sound _ _ h31, isZ_sound _ _ h23, isZ_sound _ _ h32,
    by rw [e22]; simp [gR], by rw [e33]; simp [gR], by rw [e12]; simp [vR], by rw [e13]; simp [vR]⟩

theorem nn1_le {c0 c1 : Int} (h : nn1 c0 c1 = true) {n : ℝ} (hn : 1 ≤ n) : 0 ≤ (c0 : ℝ) + c1 * n := nn1_sound h hn

theorem carrier_sound (d : LData) (h : carrierOK d = true) (n : ℝ) (hn : 1 ≤ n) :
    gR d n ≤ n - 1 ∧ |(vR d n).1| ≤ n ∧ |(vR d n).2| ≤ n := by
  simp only [carrierOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have := nn1_sound h1 hn; have := nn1_sound h2 hn; have := nn1_sound h3 hn
  have := nn1_sound h4 hn; have := nn1_sound h5 hn
  simp only [gR, vR]; push_cast at *
  refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- the box step: |a + g y| ≤ 2 (n + 1) Π - 2 when |y| ≤ 2 Π - 2, Π ≥ 1 -/
theorem box_sound (d : LData) (h : boxOK d = true) (n P : ℝ) (hn : 1 ≤ n) (hP : 1 ≤ P) (y : ℝ) (hy : |y| ≤ 2 * P - 2) :
    |(vR d n).1 + gR d n * y| ≤ 2 * ((n + 1) * P) - 2 ∧ |(vR d n).2 + gR d n * y| ≤ 2 * ((n + 1) * P) - 2 := by
  have hy0 : 0 ≤ 2 * P - 2 := le_trans (abs_nonneg _) hy
  have key : ∀ a g : ℝ, |g| ≤ n + 1 → |a| ≤ n + 1 → (|g| ≤ n ∨ |a| ≤ n) →
      |a + g * y| ≤ 2 * ((n + 1) * P) - 2 := by
    intro a g hg ha hor
    have t : |a + g * y| ≤ |a| + |g| * (2 * P - 2) := by
      calc |a + g * y| ≤ |a| + |g * y| := abs_add_le _ _
        _ ≤ |a| + |g| * (2 * P - 2) := by rw [abs_mul]; gcongr
    rcases hor with h1 | h1 <;> nlinarith [abs_nonneg g, abs_nonneg a]
  simp only [boxOK, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ <;>
  · have := nn1_sound h1 hn; have := nn1_sound h2 hn; have := nn1_sound h3 hn
    have := nn1_sound h4 hn; have := nn1_sound h5 hn; have := nn1_sound h6 hn
    simp only [gR, vR]; push_cast at *
    first
    | exact ⟨key _ _ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
          (Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)),
        key _ _ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
          (Or.inr (abs_le.2 ⟨by linarith, by linarith⟩))⟩
    | exact ⟨key _ _ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
          (Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)),
        key _ _ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
          (Or.inl (abs_le.2 ⟨by linarith, by linarith⟩))⟩

/-! ### the prefix row on level 1 -/

/-- the row of the prefix on level 1: first letter F (tier 0), middle letters `ws` listed from the last tier back -/
noncomputable def pre (n : ℕ → ℝ) (W : ℝ) (F : Ent) : List Ent → ℕ → ℝ
  | [] => fun y => if lev1 y then ev F (n 0) W 1 y else 0
  | M :: ws => fun y => if lev1 y then
      ((List.range' 1 9).map (fun x => pre n W F ws x * ev M (n (ws.length + 1)) W x y)).sum else 0

theorem sum9 (f : ℕ → ℝ) : ((List.range' 1 9).map f).sum = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [List.range', List.sum_cons]; ring

/-- the K triple and the mirrored P triple of a row -/
def kT (π : ℕ → ℝ) : Tri := (π 4, π 5, π 6)
def pT (π : ℕ → ℝ) : Tri := (π 7, π 9, π 8)

/-- the U part of a row at tier t: f = 1 with the ratio in the box and in the reachable set `Horig`, or zero -/
def UInv (n : ℕ → ℝ) (W : ℝ) (t : ℕ) (B : ℝ) (π : ℕ → ℝ) : Prop :=
  (π 1 = 1 ∧ |π 2| ≤ B ∧ |π 3| ≤ B ∧ (π 2, π 3) ∈ Horig n W t) ∨ (π 1 = 0 ∧ π 2 = 0 ∧ π 3 = 0)

/-- the running size Σ_{s ≤ t} n s -/
noncomputable def sig (n : ℕ → ℝ) (t : ℕ) : ℝ := ∑ s ∈ Finset.range (t + 1), n s

/-! ### one middle letter -/

/-- the expected level-1 block of a letter of map d and shape s -/
noncomputable def Emat (d : LData) (s : Nat) (n W : ℝ) (x y : Nat) : ℝ :=
  if x ≤ 3 ∧ y ≤ 3 then
    (if x = 1 ∧ y = 1 then 1 else if x = 1 ∧ y = 2 then (vR d n).1 else if x = 1 ∧ y = 3 then (vR d n).2
     else if x = y then gR d n else 0)
  else Poly.eval (xs n W) (lookupP (spec d s) x y)

theorem eval_Wp (n W : ℝ) : Poly.eval (xs n W) Wp = W := by simp [Wp, Poly.eval, monoEval, xs]
theorem eval_gP (d : LData) (n W : ℝ) : Poly.eval (xs n W) (gP d) = gR d n := by simp [gP, eval_aff, gR]
theorem eval_aP (d : LData) (n W : ℝ) : Poly.eval (xs n W) (aP d) = (vR d n).1 := by simp [aP, eval_aff, vR]
theorem eval_bP (d : LData) (n W : ℝ) : Poly.eval (xs n W) (bP d) = (vR d n).2 := by simp [bP, eval_aff, vR]

theorem mem_pairsR_all : (List.range 10).all (fun x => (List.range 10).all (fun y =>
    !(decide (1 ≤ x) && decide (1 ≤ y) && (decide (4 ≤ x) || decide (4 ≤ y))) || pairsR.contains (x, y))) = true := by
  decide

theorem mem_pairsR (x y : Nat) (hx1 : 1 ≤ x) (hx9 : x ≤ 9) (hy1 : 1 ≤ y) (hy9 : y ≤ 9) (h : 4 ≤ x ∨ 4 ≤ y) :
    (x, y) ∈ pairsR := by
  have h1 := List.all_eq_true.1 mem_pairsR_all x (List.mem_range.2 (by omega))
  have h2 := List.all_eq_true.1 h1 y (List.mem_range.2 (by omega))
  have h3 : (decide (1 ≤ x) && decide (1 ≤ y) && (decide (4 ≤ x) || decide (4 ≤ y))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; exact ⟨⟨hx1, hy1⟩, h⟩
  rw [h3] at h2
  simpa using h2

/-- a hinted letter has the expected block -/
theorem ev_Emat (M : Ent) (d : LData) (s : Nat) (h1 : dataMatch M d = true) (h2 : blockIs M (spec d s) = true)
    (n W : ℝ) (x y : Nat) (hx1 : 1 ≤ x) (hx9 : x ≤ 9) (hy1 : 1 ≤ y) (hy9 : y ≤ 9) :
    ev M n W x y = Emat d s n W x y := by
  unfold Emat
  split_ifs with h3 h4 h5 h6 h7
  · rw [h4.1, h4.2]; exact (dm_sound M d h1 n W).1
  · rw [h5.1, h5.2]; exact (dm_sound M d h1 n W).2.2.2.2.2.2.2.1
  · rw [h6.1, h6.2]; exact (dm_sound M d h1 n W).2.2.2.2.2.2.2.2
  · have hd := dm_sound M d h1 n W
    rcases (show (x = 2 ∧ y = 2) ∨ (x = 3 ∧ y = 3) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd.2.2.2.2.2.1
    · exact hd.2.2.2.2.2.2.1
  · have hd := dm_sound M d h1 n W
    rcases (show (x = 2 ∧ y = 1) ∨ (x = 3 ∧ y = 1) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd.2.1
    · exact hd.2.2.1
    · exact hd.2.2.2.1
    · exact hd.2.2.2.2.1
  · exact lookup_sound M _ h2 n W x y (mem_pairsR x y hx1 hx9 hy1 hy9 (by omega))

/-- the next row of a letter given by its block -/
noncomputable def nxt (E : ℕ → ℕ → ℝ) (π : ℕ → ℝ) (y : ℕ) : ℝ := ((List.range' 1 9).map (fun x => π x * E x y)).sum

theorem nxt_U (d : LData) (s : Nat) (n W : ℝ) (π : ℕ → ℝ) (hs : s < 4) :
    nxt (Emat d s n W) π 1 = π 1 ∧ nxt (Emat d s n W) π 2 = (vR d n).1 * π 1 + gR d n * π 2 ∧
      nxt (Emat d s n W) π 3 = (vR d n).2 * π 1 + gR d n * π 3 := by
  unfold nxt; simp only [sum9]
  refine ⟨?_, ?_, ?_⟩ <;> interval_cases s <;> (simp [Emat, lookupP, spec, Poly.eval] <;> ring)

theorem nxt_C0 (d : LData) (n W : ℝ) (π : ℕ → ℝ) :
    kT (nxt (Emat d 0 n W) π) = step W (.carrier (gR d n) (vR d n).1 (vR d n).2 n) (kT π) ∧
    pT (nxt (Emat d 0 n W) π) = step W (.carrier (gR d n) (vR d n).2 (vR d n).1 n) (pT π) := by
  unfold nxt kT pT; simp only [sum9, step]
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
    (simp [Emat, lookupP, spec, Poly.eval_append, eval_pneg, eval_cst, eval_Wp, eval_gP, eval_aP, eval_bP,
      Poly.eval] <;> ring)

theorem nxt_C1 (d : LData) (n W : ℝ) (π : ℕ → ℝ) :
    kT (nxt (Emat d 1 n W) π) = (π 1, (W + (vR d n).1) * π 1 + gR d n * π 2, (vR d n).2 * π 1 + gR d n * π 3) ∧
    pT (nxt (Emat d 1 n W) π) = (0, 0, 0) := by
  unfold nxt kT pT; simp only [sum9]
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
    (simp [Emat, lookupP, spec, Poly.eval_append, eval_cst, eval_Wp, eval_gP, eval_aP, eval_bP, Poly.eval] <;> ring)

theorem nxt_FC (d : LData) (n W : ℝ) (π : ℕ → ℝ) :
    kT (nxt (Emat d 2 n W) π) = (0, 0, 0) ∧
    pT (nxt (Emat d 2 n W) π) = (π 1, (W + (vR d n).2) * π 1 + gR d n * π 3, (vR d n).1 * π 1 + gR d n * π 2) := by
  unfold nxt kT pT; simp only [sum9]
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
    (simp [Emat, lookupP, spec, Poly.eval_append, eval_cst, eval_Wp, eval_gP, eval_aP, eval_bP, Poly.eval] <;> ring)

theorem nxt_X (d : LData) (n W : ℝ) (π : ℕ → ℝ) :
    kT (nxt (Emat d 3 n W) π) = (0, 0, 0) ∧ pT (nxt (Emat d 3 n W) π) = (0, 0, 0) := by
  unfold nxt kT pT; simp only [sum9]
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;> simp [Emat, lookupP, spec, Poly.eval]

/-! ### the prefix invariant -/

open EL.Path in
theorem PiT_pos (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (t : ℕ) : 2 ≤ PiT n t := by
  induction t with
  | zero => rw [(XZ_init n).1]; linarith [hn 0]
  | succ t ih => rw [PiT_succ]; nlinarith [hn (t + 1)]

open EL.Path in
theorem PiT_mono (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (s t : ℕ) (h : s ≤ t) : PiT n s ≤ PiT n t := by
  induction t with
  | zero => rw [Nat.le_zero.1 h]
  | succ t ih =>
    rcases Nat.lt_or_ge s (t + 1) with h' | h'
    · have := ih (by omega); rw [PiT_succ]; nlinarith [hn (t + 1), PiT_pos n hn t]
    · rw [Nat.le_antisymm h h']

open EL.Path in
theorem sig_le (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (t : ℕ) : sig n t ≤ PiT n t - 1 := by
  induction t with
  | zero => simp [sig, (XZ_init n).1]
  | succ t ih =>
    rw [sig, Finset.sum_range_succ, ← sig, PiT_succ]
    nlinarith [hn (t + 1), PiT_pos n hn t]

theorem sig_succ (n : ℕ → ℝ) (t : ℕ) : sig n (t + 1) = sig n t + n (t + 1) := by
  simp [sig, Finset.sum_range_succ]

theorem sig_nonneg (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (t : ℕ) : 0 ≤ sig n t :=
  Finset.sum_nonneg (fun s _ => by linarith [hn s])

theorem n_le_sig (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (s t : ℕ) (h : s ≤ t) : n s ≤ sig n t := by
  unfold sig
  exact Finset.single_le_sum (f := n) (fun i _ => by linarith [hn i]) (Finset.mem_range.2 (by omega))

theorem dormant0 (W m c σ : ℝ) : Good W m c σ (0, 0, 0) := Or.inl ⟨rfl, rfl, le_rfl⟩

theorem entry_good (W m c σ : ℝ) (hc : 1 ≤ c) (hσ : 0 ≤ σ) (y1 y2 : ℝ) (h1 : |y1| ≤ m) (h2 : |y2| ≤ m) :
    Good W m c σ (1, W + y1, y2) := by
  right; refine ⟨1, y1, y2, le_rfl, h1, h2, by simp, ?_, ?_⟩ <;> simp only [one_mul, sub_self, abs_zero] <;>
    apply div_nonneg hσ (by linarith)

theorem mem_getD (L : List Ent) (M : Ent) (h : M ∈ L) : ∃ i < L.length, M = L.getD i [] := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]⟩

theorem pre_cons (n : ℕ → ℝ) (W : ℝ) (F M : Ent) (ws : List Ent) (E : ℕ → ℕ → ℝ)
    (hE : ∀ x y, 1 ≤ x → x ≤ 9 → 1 ≤ y → y ≤ 9 → ev M (n (ws.length + 1)) W x y = E x y)
    (y : ℕ) (hy1 : 1 ≤ y) (hy9 : y ≤ 9) : pre n W F (M :: ws) y = nxt E (pre n W F ws) y := by
  simp only [pre, nxt, show lev1 y = true by simp [lev1]; omega, if_true]
  congr 1; apply List.map_congr_left; intro x hx
  rw [List.mem_range'] at hx; rw [hE x y (by omega) (by omega) hy1 hy9]

theorem pt_bound (n0 W : ℝ) (hn : 1 ≤ n0) (i : Nat) (hi : i < 9) :
    |Poly.eval (xs n0 W) (pt i).1| ≤ 2 * n0 ∧ |Poly.eval (xs n0 W) (pt i).2| ≤ 2 * n0 := by
  have hm : pt i ∈ ptsP := by unfold pt; rw [List.getD_eq_getElem _ _ (by simp [ptsP]; omega)]; exact List.getElem_mem _
  have := ptsP_H0 n0 W _ hm
  simp only [H0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2] <;> constructor <;> rw [abs_le] <;> constructor <;> linarith

open EL.Path in
/-- **the prefix invariant** (KP-STATE-RECURRENCE, KP-ALIVE-DEAD-CLASSIFICATION) -/
theorem prefix_inv (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W m c : ℝ) (hc : 1 ≤ c) (F : Ent) (hF : F ∈ TierDB.firstL) :
    ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) → (∀ t ≤ ws.length, 2 * PiT n t - 2 ≤ m) →
      (∀ t ≤ ws.length, c ≤ W - n t + 1) →
      UInv n W ws.length (2 * PiT n ws.length - 2) (pre n W F ws) ∧ Good W m c (sig n ws.length) (kT (pre n W F ws)) ∧
        Good W m c (sig n ws.length) (pT (pre n W F ws))
  | [], _, hm, _ => by
    obtain ⟨i, hi, rfl⟩ := mem_getD _ F hF
    have hfa := first_all
    rw [hfa.2.1] at hi
    have h1 := List.all_eq_true.1 hfa.1 i (List.mem_range.2 hi)
    simp only [firstOK1, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨hs, hp⟩, hrow⟩ := h1
    have hv : ∀ y, 1 ≤ y → y ≤ 9 → pre n W (TierDB.firstL.getD i []) [] y =
        Poly.eval (xs (n 0) W) (flook (fspec (pt (firstHint.getD i (9, 9)).2).1 (pt (firstHint.getD i (9, 9)).2).2
          (firstHint.getD i (9, 9)).1) y) := by
      intro y h1 h9
      simp only [pre, show lev1 y = true by simp [lev1]; omega, if_true]
      exact row_sound _ _ hrow _ _ y h1 h9
    have hP0 : 2 * PiT n 0 - 2 = 2 * n 0 := by rw [(XZ_init n).1]; ring
    have hb := pt_bound (n 0) W (hn 0) _ hp
    have hm0 := hm 0 (le_refl _)
    have hσ := sig_nonneg n hn 0
    simp only [List.length_nil]
    rw [hP0]
    generalize hq : firstHint.getD i (9, 9) = q at hv hs hp hb
    obtain ⟨s, pi⟩ := q
    simp only at hv hs hb
    have hb' : |Poly.eval (xs (n 0) W) (pt pi).1| ≤ m ∧ |Poly.eval (xs (n 0) W) (pt pi).2| ≤ m :=
      ⟨by linarith [hb.1], by linarith [hb.2]⟩
    -- f = 1 first letters are in the class of `Horig`
    have hmem : pre n W (TierDB.firstL.getD i []) [] 1 = 1 →
        (pre n W (TierDB.firstL.getD i []) [] 2, pre n W (TierDB.firstL.getD i []) [] 3) ∈ Horig n W 0 := by
      intro h1
      have hrz : rowZero (TierDB.firstL.getD i []) = false := by
        have h1' : ev (TierDB.firstL.getD i []) (n 0) W 1 1 = 1 := by rw [← h1]; simp [pre, lev1]
        by_contra hcon
        have hz : rowZero (TierDB.firstL.getD i []) = true := by simpa using hcon
        have h11 : isZ (entryP (TierDB.firstL.getD i []) 1 1) = true := by
          simp only [rowZero, Bool.and_eq_true] at hz; exact hz.1.1
        have := isZ_sound (xs (n 0) W) _ h11
        unfold ev at h1'; rw [this] at h1'; norm_num at h1'
      have hp2 : pre n W (TierDB.firstL.getD i []) [] 2 = ev (TierDB.firstL.getD i []) (n 0) W 1 2 := by simp [pre, lev1]
      have hp3 : pre n W (TierDB.firstL.getD i []) [] 3 = ev (TierDB.firstL.getD i []) (n 0) W 1 3 := by simp [pre, lev1]
      rw [hp2, hp3]
      simp only [Horig, List.mem_toFinset, List.mem_map]
      have hFm : TierDB.firstL.getD i [] ∈ TierDB.firstL := by
        rw [List.getD_eq_getElem _ _ (by rw [hfa.2.1]; exact hi)]; exact List.getElem_mem _
      exact ⟨_, List.mem_filter.2 ⟨hFm, by rw [hrz]; rfl⟩, rfl⟩
    interval_cases s
    · have hf1 : pre n W (TierDB.firstL.getD i []) [] 1 = 1 := by
        rw [hv 1 le_rfl (by norm_num)]; simp [flook, fspec, eval_cst]
      refine ⟨Or.inl ⟨hf1, ?_, ?_, hmem hf1⟩, ?_, ?_⟩
      · rw [hv 2 (by norm_num) (by norm_num)]; simpa [flook, fspec] using hb.1
      · rw [hv 3 (by norm_num) (by norm_num)]; simpa [flook, fspec] using hb.2
      · simp only [kT]; rw [hv 4 (by norm_num) (by norm_num), hv 5 (by norm_num) (by norm_num),
          hv 6 (by norm_num) (by norm_num)]; simpa [flook, fspec, Poly.eval] using dormant0 W m c (sig n 0)
      · simp only [pT]; rw [hv 7 (by norm_num) (by norm_num), hv 8 (by norm_num) (by norm_num),
          hv 9 (by norm_num) (by norm_num)]; simpa [flook, fspec, Poly.eval] using dormant0 W m c (sig n 0)
    · have hf1 : pre n W (TierDB.firstL.getD i []) [] 1 = 1 := by
        rw [hv 1 le_rfl (by norm_num)]; simp [flook, fspec, eval_cst]
      refine ⟨Or.inl ⟨hf1, ?_, ?_, hmem hf1⟩, ?_, ?_⟩
      · rw [hv 2 (by norm_num) (by norm_num)]; simpa [flook, fspec] using hb.1
      · rw [hv 3 (by norm_num) (by norm_num)]; simpa [flook, fspec] using hb.2
      · simp only [kT]; rw [hv 4 (by norm_num) (by norm_num), hv 5 (by norm_num) (by norm_num),
          hv 6 (by norm_num) (by norm_num)]
        simpa [flook, fspec, Poly.eval_append, eval_Wp, eval_cst] using entry_good W m c _ hc hσ _ _ hb'.1 hb'.2
      · simp only [pT]; rw [hv 7 (by norm_num) (by norm_num), hv 8 (by norm_num) (by norm_num),
          hv 9 (by norm_num) (by norm_num)]; simpa [flook, fspec, Poly.eval] using dormant0 W m c (sig n 0)
    · have hf1 : pre n W (TierDB.firstL.getD i []) [] 1 = 1 := by
        rw [hv 1 le_rfl (by norm_num)]; simp [flook, fspec, eval_cst]
      refine ⟨Or.inl ⟨hf1, ?_, ?_, hmem hf1⟩, ?_, ?_⟩
      · rw [hv 2 (by norm_num) (by norm_num)]; simpa [flook, fspec] using hb.1
      · rw [hv 3 (by norm_num) (by norm_num)]; simpa [flook, fspec] using hb.2
      · simp only [kT]; rw [hv 4 (by norm_num) (by norm_num), hv 5 (by norm_num) (by norm_num),
          hv 6 (by norm_num) (by norm_num)]; simpa [flook, fspec, Poly.eval] using dormant0 W m c (sig n 0)
      · simp only [pT]; rw [hv 7 (by norm_num) (by norm_num), hv 8 (by norm_num) (by norm_num),
          hv 9 (by norm_num) (by norm_num)]
        simpa [flook, fspec, Poly.eval_append, eval_Wp, eval_cst] using entry_good W m c _ hc hσ _ _ hb'.2 hb'.1
    · refine ⟨Or.inr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [hv 1 le_rfl (by norm_num)]; simp [flook, fspec, Poly.eval]
      · rw [hv 2 (by norm_num) (by norm_num)]; simp [flook, fspec, Poly.eval]
      · rw [hv 3 (by norm_num) (by norm_num)]; simp [flook, fspec, Poly.eval]
      · simp only [kT]; rw [hv 4 (by norm_num) (by norm_num), hv 5 (by norm_num) (by norm_num),
          hv 6 (by norm_num) (by norm_num)]
        left; simp [flook, fspec, Poly.eval, eval_cst]
      · simp only [pT]; rw [hv 7 (by norm_num) (by norm_num), hv 8 (by norm_num) (by norm_num),
          hv 9 (by norm_num) (by norm_num)]; simpa [flook, fspec, Poly.eval] using dormant0 W m c (sig n 0)
    · refine ⟨Or.inr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [hv 1 le_rfl (by norm_num)]; simp [flook, fspec, Poly.eval]
      · rw [hv 2 (by norm_num) (by norm_num)]; simp [flook, fspec, Poly.eval]
      · rw [hv 3 (by norm_num) (by norm_num)]; simp [flook, fspec, Poly.eval]
      · simp only [kT]; rw [hv 4 (by norm_num) (by norm_num), hv 5 (by norm_num) (by norm_num),
          hv 6 (by norm_num) (by norm_num)]; simpa [flook, fspec, Poly.eval] using dormant0 W m c (sig n 0)
      · simp only [pT]; rw [hv 7 (by norm_num) (by norm_num), hv 8 (by norm_num) (by norm_num),
          hv 9 (by norm_num) (by norm_num)]
        left; simp [flook, fspec, Poly.eval, eval_cst]
    · refine ⟨Or.inr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [hv 1 le_rfl (by norm_num)]; simp [flook, fspec, Poly.eval]
      · rw [hv 2 (by norm_num) (by norm_num)]; simp [flook, fspec, Poly.eval]
      · rw [hv 3 (by norm_num) (by norm_num)]; simp [flook, fspec, Poly.eval]
      · simp only [kT]; rw [hv 4 (by norm_num) (by norm_num), hv 5 (by norm_num) (by norm_num),
          hv 6 (by norm_num) (by norm_num)]; simpa [flook, fspec, Poly.eval] using dormant0 W m c (sig n 0)
      · simp only [pT]; rw [hv 7 (by norm_num) (by norm_num), hv 8 (by norm_num) (by norm_num),
          hv 9 (by norm_num) (by norm_num)]; simpa [flook, fspec, Poly.eval] using dormant0 W m c (sig n 0)
  | M :: ws, hws, hm, hc' => by
    obtain ⟨hU, hK, hP⟩ := prefix_inv n hn W m c hc F hF ws (fun M' h => hws M' (List.mem_cons_of_mem _ h))
      (fun t ht => hm t (by simp; omega)) (fun t ht => hc' t (by simp; omega))
    set t := ws.length with htdef
    have hlen : (M :: ws).length = t + 1 := by simp [htdef]
    rw [hlen]
    have hnt := hn (t + 1)
    have hσ := sig_nonneg n hn t
    have hPi : PiT n (t + 1) = (n (t + 1) + 1) * PiT n t := PiT_succ n t
    have hP1 : 1 ≤ PiT n t := by linarith [PiT_pos n hn t]
    have hmt : 2 * PiT n (t + 1) - 2 ≤ m := hm (t + 1) (by simp [hlen])
    have hct : c ≤ W - n (t + 1) + 1 := hc' (t + 1) (by simp [hlen])
    obtain ⟨i, hi, rfl⟩ := mem_getD _ M (hws M List.mem_cons_self)
    rw [midL_len] at hi
    have h1 := List.all_eq_true.1 mid_all i (List.mem_range.2 hi)
    unfold midOK1 at h1
    generalize hq : midHint.lookup i = q at h1
    cases q with
    | none =>
      -- no entry between level-1 states: the row vanishes
      have hz : ∀ y, 1 ≤ y → y ≤ 9 → pre n W F (TierDB.midL.getD i [] :: ws) y = 0 := by
        intro y hy1 hy9
        rw [pre_cons n W F _ ws (fun _ _ => 0) (fun x y' _ _ _ _ => ev_zero_lev11 _ h1 _ _ _ _ (by simp [lev1]; omega)
          (by simp [lev1]; omega)) y hy1 hy9]
        simp [nxt]
      refine ⟨Or.inr ⟨hz 1 le_rfl (by norm_num), hz 2 (by norm_num) (by norm_num), hz 3 (by norm_num) (by norm_num)⟩,
        ?_, ?_⟩
      · simp only [kT]; rw [hz 4 (by norm_num) (by norm_num), hz 5 (by norm_num) (by norm_num),
          hz 6 (by norm_num) (by norm_num)]; exact dormant0 _ _ _ _
      · simp only [pT]; rw [hz 7 (by norm_num) (by norm_num), hz 8 (by norm_num) (by norm_num),
          hz 9 (by norm_num) (by norm_num)]; exact dormant0 _ _ _ _
    | some q =>
      obtain ⟨di, s⟩ := q
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
      obtain ⟨⟨⟨⟨⟨hdi, hs⟩, hdm⟩, hbl⟩, hbox⟩, hcar⟩ := h1
      set d := dOf di
      have hE := fun x y h1 h2 h3 h4 => ev_Emat _ d s hdm hbl (n (t + 1)) W x y h1 h2 h3 h4
      have hpc := pre_cons n W F _ ws _ hE
      have hcol : ∀ y, 1 ≤ y → y ≤ 9 → pre n W F (TierDB.midL.getD i [] :: ws) y =
          nxt (Emat d s (n (t + 1)) W) (pre n W F ws) y := hpc
      have hkT : kT (pre n W F (TierDB.midL.getD i [] :: ws)) = kT (nxt (Emat d s (n (t + 1)) W) (pre n W F ws)) := by
        simp only [kT]; rw [hcol 4 (by norm_num) (by norm_num), hcol 5 (by norm_num) (by norm_num),
          hcol 6 (by norm_num) (by norm_num)]
      have hpT : pT (pre n W F (TierDB.midL.getD i [] :: ws)) = pT (nxt (Emat d s (n (t + 1)) W) (pre n W F ws)) := by
        simp only [pT]; rw [hcol 7 (by norm_num) (by norm_num), hcol 8 (by norm_num) (by norm_num),
          hcol 9 (by norm_num) (by norm_num)]
      obtain ⟨u1, u2, u3⟩ := nxt_U d s (n (t + 1)) W (pre n W F ws) hs
      rw [← hcol 1 le_rfl (by norm_num)] at u1; rw [← hcol 2 (by norm_num) (by norm_num)] at u2
      rw [← hcol 3 (by norm_num) (by norm_num)] at u3
      -- the U part and the new ratio
      have hbx := box_sound d hbox (n (t + 1)) (PiT n t) hnt hP1
      have hcm : TierDB.midL.getD i [] ∈ classMid := by
        have hMm : TierDB.midL.getD i [] ∈ TierDB.midL := by
          rw [List.getD_eq_getElem _ _ (by rw [midL_len]; exact hi)]; exact List.getElem_mem _
        refine List.mem_filter.2 ⟨hMm, ?_⟩
        cases hz : uuZero (TierDB.midL.getD i []) with
        | false => rfl
        | true =>
          exfalso
          have h11 : isZ (entryP (TierDB.midL.getD i []) 1 1) = true := by
            have := List.all_eq_true.1 hz 1 (by simp); exact List.all_eq_true.1 this 1 (by simp)
          have := isZ_sound (xs (n (t + 1)) W) _ h11
          have e := (dm_sound _ d hdm (n (t + 1)) W).1
          unfold ev at e; rw [this] at e; norm_num at e
      have hU' : UInv n W (t + 1) (2 * PiT n (t + 1) - 2) (pre n W F (TierDB.midL.getD i [] :: ws)) := by
        rcases hU with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3⟩
        · left; refine ⟨by rw [u1, e1], ?_, ?_, ?_⟩
          · rw [u2, e1, mul_one, hPi]; exact (hbx _ e2).1
          · rw [u3, e1, mul_one, hPi]; exact (hbx _ e3).2
          · have hdd := dm_sound _ d hdm (n (t + 1)) W
            have hbm : blockMap (TierDB.midL.getD i []) (n (t + 1)) W (pre n W F ws 2, pre n W F ws 3) =
                (pre n W F (TierDB.midL.getD i [] :: ws) 2, pre n W F (TierDB.midL.getD i [] :: ws) 3) := by
              simp only [blockMap, hdd.2.2.2.2.2.1, hdd.2.2.2.2.2.2.1, hdd.2.2.2.2.2.2.2.1, hdd.2.2.2.2.2.2.2.2,
                hdd.2.2.2.1, hdd.2.2.2.2.1]
              rw [u2, u3, e1]; ext <;> simp <;> ring
            rw [← hbm]
            simp only [Horig, mem_foldr_union, Finset.mem_image]
            exact ⟨_, hcm, _, e4, rfl⟩
        · right; refine ⟨by rw [u1, e1], by rw [u2, e1, e2]; ring, by rw [u3, e1, e3]; ring⟩
      refine ⟨hU', ?_⟩
      rw [hkT, hpT, sig_succ]
      have hσ' : 0 ≤ sig n t + n (t + 1) := by linarith
      interval_cases s
      · -- carriers
        have hcs := carrier_sound d (by simpa using hcar) (n (t + 1)) hnt
        obtain ⟨k0, p0⟩ := nxt_C0 d (n (t + 1)) W (pre n W F ws)
        rw [k0, p0]
        have hcg : ∀ (mvg a b nn : ℝ) (a' b' : ℝ), Mv.carrier (gR d (n (t + 1))) a' b' (n (t + 1)) = .carrier mvg a b nn →
            c ≤ W - mvg := by
          intro mvg a b nn a' b' h; injection h with h1; rw [← h1]; linarith [hcs.1]
        constructor
        · have := good_step W m c (sig n t) hc hσ (.carrier (gR d (n (t + 1))) (vR d (n (t + 1))).1 (vR d (n (t + 1))).2
            (n (t + 1))) ⟨hcs.1, hcs.2.1, hcs.2.2, by linarith⟩ (fun g a b nn h => hcg g a b nn _ _ h) _ hK
          simpa [size] using this
        · have := good_step W m c (sig n t) hc hσ (.carrier (gR d (n (t + 1))) (vR d (n (t + 1))).2 (vR d (n (t + 1))).1
            (n (t + 1))) ⟨hcs.1, hcs.2.2, hcs.2.1, by linarith⟩ (fun g a b nn h => hcg g a b nn _ _ h) _ hP
          simpa [size] using this
      · -- C1: entry of K
        obtain ⟨k0, p0⟩ := nxt_C1 d (n (t + 1)) W (pre n W F ws)
        rw [k0, p0]
        refine ⟨?_, dormant0 _ _ _ _⟩
        rcases hU' with ⟨e1, e2, e3, -⟩ | ⟨e1, e2, e3⟩
        · rcases hU with ⟨f1, -, -, -⟩ | ⟨f1, -, -⟩
          · rw [f1]
            have := entry_good W m c _ hc hσ' _ _ (le_trans (by rw [u2, f1, mul_one] at e2; exact e2) hmt)
              (le_trans (by rw [u3, f1, mul_one] at e3; exact e3) hmt)
            convert this using 2 <;> ring
          · exfalso; rw [u1, f1] at e1; norm_num at e1
        · rcases hU with ⟨f1, -, -, -⟩ | ⟨f1, f2, f3⟩
          · exfalso; rw [u1, f1] at e1; norm_num at e1
          · rw [f1, f2, f3]; simpa using dormant0 W m c (sig n t + n (t + 1))
      · -- FC: entry of P (mirrored)
        obtain ⟨k0, p0⟩ := nxt_FC d (n (t + 1)) W (pre n W F ws)
        rw [k0, p0]
        refine ⟨dormant0 _ _ _ _, ?_⟩
        rcases hU' with ⟨e1, e2, e3, -⟩ | ⟨e1, e2, e3⟩
        · rcases hU with ⟨f1, -, -, -⟩ | ⟨f1, -, -⟩
          · rw [f1]
            have := entry_good W m c _ hc hσ' _ _ (le_trans (by rw [u3, f1, mul_one] at e3; exact e3) hmt)
              (le_trans (by rw [u2, f1, mul_one] at e2; exact e2) hmt)
            convert this using 2 <;> ring
          · exfalso; rw [u1, f1] at e1; norm_num at e1
        · rcases hU with ⟨f1, -, -, -⟩ | ⟨f1, f2, f3⟩
          · exfalso; rw [u1, f1] at e1; norm_num at e1
          · rw [f1, f2, f3]; simpa using dormant0 W m c (sig n t + n (t + 1))
      · obtain ⟨k0, p0⟩ := nxt_X d (n (t + 1)) W (pre n W F ws)
        rw [k0, p0]; exact ⟨dormant0 _ _ _ _, dormant0 _ _ _ _⟩

open EL.Path in
/-- **the K term of a single-variable prefix at the cut** (KP-GENERAL-LOWER-BOUND, KTERM): with m = 2 Π_t - 2 and
W ≥ 2 Π_t - 3, the K term against a K row (s_c, k₁, k₂) with k₁ ≥ 0 and E - |s_c| ≥ 0 is ≥ 0 -/
theorem prefix_K (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent)
    (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hW : 2 * PiT n ws.length - 3 ≤ W) (sc k1 k2 : ℝ) (hk1 : 0 ≤ k1)
    (hE : |sc| + |k2| * (2 * PiT n ws.length - 2 + 1) ≤ k1 * (W - (2 * PiT n ws.length - 2) - 1)) :
    0 ≤ sc * pre n W F ws 4 + k1 * pre n W F ws 5 + k2 * pre n W F ws 6 := by
  set L := ws.length
  set N := sig n L
  have hN := sig_le n hn L
  have hP2 := PiT_pos n hn L
  have hc : 1 ≤ W - N + 1 := by linarith
  have hinv := prefix_inv n hn W (2 * PiT n L - 2) (W - N + 1) hc F hF ws hws
    (fun t ht => by have := PiT_mono n hn t L ht; linarith)
    (fun t ht => by have := n_le_sig n hn t L ht; linarith)
  exact kp_value W _ (W - N + 1) N hc (sig_nonneg n hn L) (by linarith) _ hinv.2.1 sc k1 k2 hk1 hE

open EL.Path in
/-- **the P term** (KP-MIRROR-TRANSFER): the same bound for the mirrored P row (p, q₂, q₁) -/
theorem prefix_P (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent)
    (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hW : 2 * PiT n ws.length - 3 ≤ W) (p q1 q2 : ℝ) (hq2 : 0 ≤ q2)
    (hE : |p| + |q1| * (2 * PiT n ws.length - 2 + 1) ≤ q2 * (W - (2 * PiT n ws.length - 2) - 1)) :
    0 ≤ p * pre n W F ws 7 + q1 * pre n W F ws 8 + q2 * pre n W F ws 9 := by
  set L := ws.length
  set N := sig n L
  have hN := sig_le n hn L
  have hP2 := PiT_pos n hn L
  have hc : 1 ≤ W - N + 1 := by linarith
  have hinv := prefix_inv n hn W (2 * PiT n L - 2) (W - N + 1) hc F hF ws hws
    (fun t ht => by have := PiT_mono n hn t L ht; linarith)
    (fun t ht => by have := n_le_sig n hn t L ht; linarith)
  have := kp_value W _ (W - N + 1) N hc (sig_nonneg n hn L) (by linarith) _ hinv.2.2 p q2 q1 hq2 hE
  simp only [pT] at this; linarith

end EL.PrefixKP
