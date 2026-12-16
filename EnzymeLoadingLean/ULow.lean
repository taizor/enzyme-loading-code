/-
  Phase 10 (A): the U parts of the class S88 on a low-dimensional relaxed region.

  * `W_link`: on every actual path with W ≥ W* (T = m + 4 ≥ 4), at the cut L - 2 = m + 1,
        W + 1 ≥ 2 b Π + b c X     (b = n_{L-1}, c = n_L, Π = Π_{L-2}, X = X_{L-2}),
    from w ≥ 0 at the region point and β_{L-1} = 2 b Π + b c X + b c [m odd] (both parities).
  * `h_sided`: for every direction d, h_t(d) ≤ X max(|d₁|, |d₂|) + Z min(|d₁|, |d₂|) (the eight pieces: PREM-SIDED,
    DIAG, axis bounds; X + Z + 1 = 2Π).
  * The test `uLowOK` of a U part (s_f, s₁, s₂) (packed polynomials in b, c, W): the eight polynomials
        s_f ± X s₁ ± Z s₂,   s_f ± Z s₁ ± X s₂
    have nonnegative coefficients after the substitution, in five variables B, C, Xq, R, V ≥ 0,
        b = 1 + B, c = 1 + C, Π = Xq + R + 2, X = Π + Xq, Z = R + 1, W = 2 b Π + b c X - 1 + V,
    which parametrises exactly the relaxed region b, c ≥ 1, Π ≤ X ≤ 2Π - 2 (Z = 2Π - 1 - X ≥ 1),
    W + 1 ≥ 2 b Π + b c X.  No fraction, no parity split.
  * `uLow_sound`: the test implies s_f ≥ X max(|s₁|, |s₂|) + Z min(|s₁|, |s₂|) on the relaxed region, hence
    (C1) s_f - h_{L-2}(-s_U) ≥ 0 on every actual path (`C1U_of_uLow`, the obligation `EL.S88Asm.C1U`).
  The coarser crude bound X (|s₁| + |s₂|) is implied by the sided one (`EL.S64.sided_le_crude`); the test above is the
  sided one.  The relaxed region is larger than the region of v2.31 (seven variables): a failing test says nothing
  about (C1) on the actual paths.
-/
import EnzymeLoadingLean.S88Asm

namespace EL.ULow
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.Support EL.S64 EL.KPCov EL.S88Asm

/-! ### the link W ↔ (b, c, Π, X) at the cut -/

theorem W_link (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    2 * n (m + 2) * PiT n (m + 1) + n (m + 2) * n (m + 3) * XT n (m + 1) ≤ W + 1 := by
  obtain ⟨hx, -⟩ := region_and_G_all n m hn W hW
  obtain ⟨eA, eB, eC, eN, eS0, eS1, ew⟩ := eval_base n m W
  have hw : 0 ≤ W + 1 - beta n (m + 3) (m + 2) := by rw [← ew]; simpa [w] using hx 6
  obtain ⟨hPp, hXp, -⟩ := cut_m n m W
  have hPi : PiT n m = (n 0 + 1) * Pim n m := by unfold PiT Pim; exact prI_zero n (m + 1) (by omega)
  obtain ⟨eX, -, eP⟩ := cut_lvl2 n m W (decide (Odd m)) rfl
  have hL : L2 (decide (Odd m)) = lvl2 (F (decide (Odd m))).1 (F (decide (Odd m))).2.1 (F (decide (Odd m))).2.2.1
      (1 + A) (decide (Odd m)) := rfl
  rw [hL, F_Pp, F_Xp, F_Zp] at eX eP
  simp only [lvl2, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one, hPp, hXp, eA] at eX eP
  have hS : XT n m = PiT n m + S0r n m := by rw [← hXp, ← hPp]; simp only [Expr.eval_add', eS0]
  have hb := hn (m + 2); have hc := hn (m + 3); have ha := hn (m + 1)
  rcases Nat.even_or_odd m with h | h
  · have h1 : decide (Odd m) = false := by simp [Nat.not_odd_iff_even.2 h]
    rw [h1] at eX; simp only [Bool.false_eq_true, if_false, Expr.eval_add', Expr.eval_ofNat, Nat.cast_one, eA] at eX
    rw [betaL1_even m h, ← hPi] at hw
    rw [← eX, ← eP, hS]
    have key : 2 * n (m + 2) * ((n (m + 1) + 1) * PiT n m) + n (m + 2) * n (m + 3) *
        ((n (m + 1) + 1) * (PiT n m + S0r n m) + n (m + 1)) =
        n (m + 2) * (PiT n m * (n (m + 1) + 1) * (n (m + 3) + 2) + n (m + 3) * ((n (m + 1) + 1) * S0r n m + n (m + 1))) := by
      ring
    linarith
  · have h1 : decide (Odd m) = true := by simp [h]
    rw [h1] at eX; simp only [if_true, Expr.eval_ofNat, Nat.cast_zero, add_zero] at eX
    rw [betaL1_eq m h, ← hPi] at hw
    rw [← eX, ← eP, hS]
    have key : 2 * n (m + 2) * ((n (m + 1) + 1) * PiT n m) + n (m + 2) * n (m + 3) * ((n (m + 1) + 1) * (PiT n m + S0r n m)) + n (m + 2) * n (m + 3) =
        n (m + 2) * (PiT n m * (n (m + 1) + 1) * (n (m + 3) + 2) + n (m + 3) * ((n (m + 1) + 1) * S0r n m + 1)) := by
      ring
    nlinarith [mul_pos (by linarith : (0 : ℝ) < n (m + 2)) (by linarith : (0 : ℝ) < n (m + 3))]

/-! ### the sided bound of the support function, valid for every direction -/

theorem pieceBnd_le (d1 d2 X Z P : ℝ) (par s1 s2 big : Bool) (hXZ : X + Z + 1 = 2 * P) (hZ : 0 ≤ Z) (hP : 1 ≤ P)
    (hc : ∀ c ∈ pieceCons d1 d2 s1 s2 big, 0 ≤ c) :
    pieceBnd d1 d2 X Z P par s1 s2 big ≤
      X * (if big then (if s2 then d2 else -d2) else (if s1 then d1 else -d1)) +
      Z * (if big then (if s1 then d1 else -d1) else (if s2 then d2 else -d2)) := by
  have c1 := hc _ (List.mem_cons_self ..)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  try simp only [pieceCons] at c1 c2 c3
  unfold pieceBnd
  cases par <;> cases s1 <;> cases s2 <;> cases big <;> simp at c1 c2 c3 ⊢ <;> nlinarith

/-- **the sided bound** h_t(d) ≤ X max(|d₁|, |d₂|) + Z min(|d₁|, |d₂|), every direction -/
theorem h_sided (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (d1 d2 : ℝ) :
    hT n t (d1, d2) ≤ XT n t * max |d1| |d2| + ZT n t * min |d1| |d2| := by
  have hXZ := XZ_sum n t
  obtain ⟨hP2, -, hZ0, -, -, -⟩ := XZ_bounds n hn t
  have e1 : (if decide (0 ≤ d1) then d1 else -d1) = |d1| := by
    by_cases h : 0 ≤ d1
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.1 h)]
  have e2 : (if decide (0 ≤ d2) then d2 else -d2) = |d2| := by
    by_cases h : 0 ≤ d2
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.1 h)]
  have hc : ∀ c ∈ pieceCons d1 d2 (decide (0 ≤ d1)) (decide (0 ≤ d2)) (decide (|d1| ≤ |d2|)), 0 ≤ c := by
    simp only [pieceCons, e1, e2, List.mem_cons, List.mem_nil_iff, or_false]
    rintro c (rfl | rfl | rfl)
    · exact abs_nonneg _
    · exact abs_nonneg _
    · by_cases hb : |d1| ≤ |d2| <;> simp [hb] <;> linarith
  have := le_trans (piece_bound n hn t d1 d2 _ _ _ hc)
    (pieceBnd_le d1 d2 (XT n t) (ZT n t) (PiT n t) (decide (Odd t)) _ _ _ hXZ hZ0 (by linarith) hc)
  rw [e1, e2] at this
  by_cases hb : |d1| ≤ |d2|
  · simp only [hb, decide_true, if_true] at this; rw [max_eq_right hb, min_eq_left hb]; exact this
  · simp only [hb, decide_false, Bool.false_eq_true, if_false] at this
    rw [max_eq_left (not_le.1 hb).le, min_eq_right (not_le.1 hb).le]; exact this

/-! ### the low-dimensional test (variables 0..4 = B, C, Xq, R, V) -/

def qB : Poly := [(1, []), (1, [1])]
def qC : Poly := [(1, []), (1, [0, 1])]
def qXq : Poly := [(1, [0, 0, 1])]
def qR : Poly := [(1, [0, 0, 0, 1])]
def qV : Poly := [(1, [0, 0, 0, 0, 1])]
/-- Π = Xq + R + 2 -/
def qP : Poly := merge (merge qXq qR) (pc_ 2)
/-- X = Π + Xq -/
def qX : Poly := merge qP qXq
/-- Z = R + 1 -/
def qZ : Poly := merge qR (pc_ 1)
/-- W = 2 b Π + b c X - 1 + V -/
def qW : Poly := merge (merge (merge (Poly.mul (pc_ 2) (Poly.mul qB qP)) (Poly.mul (Poly.mul qB qC) qX)) (pc_ (-1))) qV

/-- p(b, c, W) after the substitution -/
def toU (p : KPoly) : Poly :=
  p.foldr (fun t acc => merge (Poly.mul (pc_ t.1)
    (Poly.mul (powP qB (dig t.2 0)) (Poly.mul (powP qC (dig t.2 1)) (powP qW (dig t.2 2))))) acc) []

/-- s_f + a₁ A₁ s₁ + a₂ A₂ s₂ -/
def uT (sf s1 s2 : KPoly) (A1 A2 : Poly) (a1 a2 : Int) : Poly :=
  merge (merge (toU sf) (Poly.mul (pc_ a1) (Poly.mul A1 (toU s1)))) (Poly.mul (pc_ a2) (Poly.mul A2 (toU s2)))

def uTests (sf s1 s2 : KPoly) : List Poly :=
  [uT sf s1 s2 qX qZ 1 1, uT sf s1 s2 qX qZ 1 (-1), uT sf s1 s2 qX qZ (-1) 1, uT sf s1 s2 qX qZ (-1) (-1),
   uT sf s1 s2 qZ qX 1 1, uT sf s1 s2 qZ qX 1 (-1), uT sf s1 s2 qZ qX (-1) 1, uT sf s1 s2 qZ qX (-1) (-1)]

def cTests (sf s1 s2 : KPoly) : List Poly :=
  [uT sf s1 s2 qX qX 1 1, uT sf s1 s2 qX qX 1 (-1), uT sf s1 s2 qX qX (-1) 1, uT sf s1 s2 qX qX (-1) (-1)]

/-- the test of a U part: the crude test (4 polynomials, X (|s₁| + |s₂|)) or the sided test (8 polynomials) -/
def uLowOK (sf s1 s2 : KPoly) : Bool := (cTests sf s1 s2).all allNonneg || (uTests sf s1 s2).all allNonneg

/-- the test of the U class u (representative tail, components 1..3) -/
def uclsOK (u : Nat) : Bool :=
  let q := gd TailData.uRepC u 0
  uLowOK ((ct q).getD 0 []) ((ct q).getD 1 []) ((ct q).getD 2 [])

/-! ### soundness -/

theorem urep_lt : (List.range 1716).all (fun u => decide (gd TailData.uRepC u 0 < 2907)) = true := by decide +kernel

noncomputable def yU (b c P X W : ℝ) : Nat → ℝ := fun i =>
  if i = 0 then b - 1 else if i = 1 then c - 1 else if i = 2 then X - P else if i = 3 then 2 * P - 2 - X else
  if i = 4 then W + 1 - 2 * b * P - b * c * X else 0

theorem yU_vals (b c P X W : ℝ) :
    Poly.eval (yU b c P X W) qB = b ∧ Poly.eval (yU b c P X W) qC = c ∧ Poly.eval (yU b c P X W) qX = X ∧
      Poly.eval (yU b c P X W) qZ = 2 * P - 1 - X ∧ Poly.eval (yU b c P X W) qW = W := by
  have eP : Poly.eval (yU b c P X W) qP = P := by
    simp [qP, qXq, qR, Poly.eval_merge, eval_pc, Poly.eval, monoEval, yU]; ring
  have eB : Poly.eval (yU b c P X W) qB = b := by simp [qB, Poly.eval, monoEval, yU]
  have eC : Poly.eval (yU b c P X W) qC = c := by simp [qC, Poly.eval, monoEval, yU]
  have eX : Poly.eval (yU b c P X W) qX = X := by
    simp only [qX, Poly.eval_merge, eP]; simp [qXq, Poly.eval, monoEval, yU]
  refine ⟨eB, eC, eX, ?_, ?_⟩
  · simp [qZ, qR, Poly.eval_merge, eval_pc, Poly.eval, monoEval, yU]; ring
  · simp only [qW, Poly.eval_merge, Poly.eval_mul, eval_pc, eP, eB, eC, eX]
    simp [qV, Poly.eval, monoEval, yU]; ring

theorem toU_sound (b c P X W : ℝ) (p : KPoly) (hp : PG S3 14 p) :
    Poly.eval (yU b c P X W) (toU p) = kEval (tv b c W) p := by
  obtain ⟨eB, eC, -, -, eW⟩ := yU_vals b c P X W
  induction p with
  | nil => simp [toU, Poly.eval, kEval_nil]
  | cons t p ih =>
    have hp' : PG S3 14 p := fun t' ht' => hp t' (List.mem_cons_of_mem _ ht')
    simp only [toU, List.foldr_cons] at ih ⊢
    rw [Poly.eval_merge, ih hp', kEval_cons, keyEval_tv b c W 14 t.2 (hp t List.mem_cons_self)]
    simp only [Poly.eval_mul, eval_pc, eval_powP, eB, eC, eW]; ring

theorem yU_nonneg (b c P X W : ℝ) (hb : 1 ≤ b) (hc : 1 ≤ c) (hPX : P ≤ X) (hX : X ≤ 2 * P - 2)
    (hW : 2 * b * P + b * c * X ≤ W + 1) : ∀ i, 0 ≤ yU b c P X W i := by
  intro i; unfold yU; split_ifs <;> linarith

/-- **soundness of the low-dimensional test**: s_f ≥ X max(|s₁|, |s₂|) + Z min(|s₁|, |s₂|) on the relaxed region -/
theorem uLow_sound (sf s1 s2 : KPoly) (h1 : PG S3 14 sf) (h2 : PG S3 14 s1) (h3 : PG S3 14 s2)
    (h : uLowOK sf s1 s2 = true) (b c P X W : ℝ) (hb : 1 ≤ b) (hc : 1 ≤ c) (hPX : P ≤ X) (hX : X ≤ 2 * P - 2)
    (hW : 2 * b * P + b * c * X ≤ W + 1) :
    X * max |kEval (tv b c W) s1| |kEval (tv b c W) s2| + (2 * P - 1 - X) * min |kEval (tv b c W) s1| |kEval (tv b c W) s2|
      ≤ kEval (tv b c W) sf := by
  have hy := yU_nonneg b c P X W hb hc hPX hX hW
  obtain ⟨-, -, eX, eZ, -⟩ := yU_vals b c P X W
  have ev : ∀ A1 A2 a1 a2, Poly.eval (yU b c P X W) (uT sf s1 s2 A1 A2 a1 a2) =
      kEval (tv b c W) sf + a1 * Poly.eval (yU b c P X W) A1 * kEval (tv b c W) s1 +
        a2 * Poly.eval (yU b c P X W) A2 * kEval (tv b c W) s2 := by
    intro A1 A2 a1 a2
    simp only [uT, Poly.eval_merge, Poly.eval_mul, eval_pc, toU_sound b c P X W _ h1, toU_sound b c P X W _ h2,
      toU_sound b c P X W _ h3]; ring
  have hZX : 2 * P - 1 - X ≤ X := by linarith
  have hZ0 : 0 ≤ 2 * P - 1 - X := by linarith
  set u1 := kEval (tv b c W) s1; set u2 := kEval (tv b c W) s2; set f := kEval (tv b c W) sf
  have hmm : X * max |u1| |u2| + (2 * P - 1 - X) * min |u1| |u2| ≤ X * (|u1| + |u2|) := by
    rcases le_total |u1| |u2| with hl | hl
    · rw [max_eq_right hl, min_eq_left hl]; nlinarith [abs_nonneg u1]
    · rw [max_eq_left hl, min_eq_right hl]; nlinarith [abs_nonneg u2]
  simp only [uLowOK, Bool.or_eq_true] at h
  rcases h with h | h
  · have hT := List.all_eq_true.1 h
    have t : ∀ a1 a2, uT sf s1 s2 qX qX a1 a2 ∈ cTests sf s1 s2 → 0 ≤ f + a1 * X * u1 + a2 * X * u2 := by
      intro a1 a2 hm; have := Poly.eval_nonneg _ hy _ (hT _ hm); rw [ev, eX] at this; exact this
    have q1 := t 1 1 (by simp [cTests]); have q2 := t 1 (-1) (by simp [cTests])
    have q3 := t (-1) 1 (by simp [cTests]); have q4 := t (-1) (-1) (by simp [cTests])
    push_cast at q1 q2 q3 q4
    have A : X * (|u1| + |u2|) ≤ f := by
      rcases abs_cases u1 with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases u2 with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1, e2] <;>
        linarith
    linarith
  have hT := List.all_eq_true.1 h
  have t : ∀ A1 A2 a1 a2, uT sf s1 s2 A1 A2 a1 a2 ∈ uTests sf s1 s2 →
      0 ≤ f + a1 * Poly.eval (yU b c P X W) A1 * u1 + a2 * Poly.eval (yU b c P X W) A2 * u2 := by
    intro A1 A2 a1 a2 hm; rw [← ev]; exact Poly.eval_nonneg _ hy _ (hT _ hm)
  have q1 := t qX qZ 1 1 (by simp [uTests]); have q2 := t qX qZ 1 (-1) (by simp [uTests])
  have q3 := t qX qZ (-1) 1 (by simp [uTests]); have q4 := t qX qZ (-1) (-1) (by simp [uTests])
  have q5 := t qZ qX 1 1 (by simp [uTests]); have q6 := t qZ qX 1 (-1) (by simp [uTests])
  have q7 := t qZ qX (-1) 1 (by simp [uTests]); have q8 := t qZ qX (-1) (-1) (by simp [uTests])
  rw [eX, eZ] at q1 q2 q3 q4 q5 q6 q7 q8
  push_cast at q1 q2 q3 q4 q5 q6 q7 q8
  have A : X * |u1| + (2 * P - 1 - X) * |u2| ≤ f := by
    rcases abs_cases u1 with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases u2 with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1, e2] <;> linarith
  have B : (2 * P - 1 - X) * |u1| + X * |u2| ≤ f := by
    rcases abs_cases u1 with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases u2 with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1, e2] <;> linarith
  rcases le_total |u1| |u2| with hl | hl
  · rw [max_eq_right hl, min_eq_left hl]; linarith
  · rw [max_eq_left hl, min_eq_right hl]; linarith

/-- **the obligation C1U from the test** (U-RELAXATION-SOUNDNESS): on every actual path with W ≥ W* -/
theorem C1U_of_uLow (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (u : Nat)
    (hu : u < 1716) (h : uclsOK u = true) : C1U n W m u := by
  intro y hy
  have hq : gd TailData.uRepC u 0 < 2907 := by
    have := List.all_eq_true.1 urep_lt u (List.mem_range.2 hu); simpa using this
  have hg := (ct_rep _ hq).2
  set b := n (m + 2); set c := n (m + 3)
  set X := XT n (m + 1); set P := PiT n (m + 1)
  obtain ⟨hP2, hPX, hZ0, -, hX2, -⟩ := XZ_bounds n hn (m + 1)
  obtain ⟨hZ1, -⟩ := XZ_inv n hn (m + 1)
  have hsum := XZ_sum n (m + 1)
  have hs := uLow_sound _ _ _ (hg 0 (by norm_num)) (hg 1 (by norm_num)) (hg 2 (by norm_num)) h b c P X W
    (hn _) (hn _) hPX (by linarith) (W_link n hn m W hW)
  have hsd := h_sided n hn (m + 1) (-kEval (tv b c W) ((ct (gd TailData.uRepC u 0)).getD 1 []))
    (-kEval (tv b c W) ((ct (gd TailData.uRepC u 0)).getD 2 []))
  rw [abs_neg, abs_neg] at hsd
  have hZe : ZT n (m + 1) = 2 * P - 1 - X := by linarith
  rw [hZe] at hsd
  have hle := le_h (Ht n (m + 1)) (Ht_ne n _) (-kEval (tv b c W) ((ct (gd TailData.uRepC u 0)).getD 1 []),
    -kEval (tv b c W) ((ct (gd TailData.uRepC u 0)).getD 2 [])) y (by rw [← Horig_eq n W]; exact hy)
  unfold hT at hsd
  unfold ip at hle; simp only at hle
  linarith

theorem pilot_u : [214, 942, 1, 24, 0].map uclsOK = [false, true, true, true, false] := by decide +kernel

end EL.ULow
