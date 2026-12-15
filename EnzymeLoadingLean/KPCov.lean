/-
  Phase 09 (B3, B5, B6): the coefficient test of the K rows of the class S88 (rise at L - 1), in four variables.

  For a K row (s_c, k₁, k₂) (polynomials in b, c, W) and m + 1 = μ the test is
      k₁ ≥ 0  and  k₁ (W - μ) ± k₂ μ ± s_c ≥ 0  (all four signs),
  i.e. k₁ ≥ 0 and E - |s_c| ≥ 0 with E = k₁ (W - m - 1) - |k₂| (m + 1) (`kp_row_sound`).  It is proved on the relaxed
  region   b, c ≥ 1,  μ ≥ 7,  (μ + 1)(b c + 2 b - 2) + 2 b c ≤ 2 (W - μ),
  which the S88 region implies (Lemma S89, `S89_all`, with μ = 2 Π_{L-2} - 1, `region_kp`).  The variables of the
  test are B = b - 1, C = c - 1, M = μ - 7 and Dp = 2 (W - μ) - (μ + 1)(b c + 2 b - 2) - 2 b c, all ≥ 0; the test
  multiplies by 16 so that 2W, 2D are integral polynomials.  Both parities of T are covered at once (the relaxed region
  does not depend on the parity).  This is a different, coarser relaxation than the region test of v2.31
  (verify_s88.py, seven region variables); it was found by the exploration of Phase 09 to pass on all 1,178 rows.
-/
import EnzymeLoadingLean.TailKP
import EnzymeLoadingLean.ConeCert

namespace EL.KPCov
open EL EL.LGen EL.TailCov EL.S88 EL.Cone

/-! ### polynomials of the test (variables 0..3 = B, C, M, Dp) -/

def pB : Poly := [(1, []), (1, [1])]
def pC : Poly := [(1, []), (1, [0, 1])]
def pMu : Poly := [(7, []), (1, [0, 0, 1])]
def pDp : Poly := [(1, [0, 0, 0, 1])]
def pc_ (c : Int) : Poly := [(c, [])]
/-- 2D = (μ + 1)(b c + 2 b - 2) + 2 b c + Dp -/
def pD2 : Poly :=
  merge (merge (Poly.mul (merge pMu (pc_ 1)) (merge (merge (Poly.mul pB pC) (Poly.mul (pc_ 2) pB)) (pc_ (-2))))
    (Poly.mul (pc_ 2) (Poly.mul pB pC))) pDp
/-- 2W = 2μ + 2D -/
def pW2 : Poly := merge (Poly.mul (pc_ 2) pMu) pD2

/-- 2^k · p(b, c, W) for a packed row p (variables b = 0, c = 1, W = 2) of W-degree ≤ k -/
def toS (k : Nat) (p : KPoly) : Poly :=
  p.foldr (fun t acc => merge (Poly.mul (pc_ (t.1 * 2 ^ (k - dig t.2 2)))
    (Poly.mul (powP pB (dig t.2 0)) (Poly.mul (powP pC (dig t.2 1)) (powP pW2 (dig t.2 2))))) acc) []

def wdegOK (k : Nat) (p : KPoly) : Bool := p.all (fun t => dig t.2 2 ≤ k)

/-- the five polynomials of the test of one K row (s_c, k₁, k₂): 8 k₁ and 16 (k₁ (W - μ) ± k₂ μ ± s_c) -/
def kpT (sc k1 k2 : KPoly) (s1 s2 : Int) : Poly :=
  merge (merge (Poly.mul (toS 3 k1) pD2) (Poly.mul (pc_ s1) (Poly.mul (toS 4 k2) pMu))) (Poly.mul (pc_ s2) (toS 4 sc))

def kpTests (sc k1 k2 : KPoly) : List Poly :=
  [toS 3 k1, kpT sc k1 k2 1 1, kpT sc k1 k2 1 (-1), kpT sc k1 k2 (-1) 1, kpT sc k1 k2 (-1) (-1)]

/-- the test of one K row (s_c, k₁, k₂) -/
def kpOK (sc k1 k2 : KPoly) : Bool :=
  wdegOK 3 k1 && wdegOK 4 k2 && wdegOK 4 sc && (kpTests sc k1 k2).all allNonneg

/-- the test of the K row of the representative of K class j -/
def kclsOK (j : Nat) : Bool :=
  let q := gd TailData.kRepC j 0
  kpOK ((ct q).getD 3 []) ((ct q).getD 4 []) ((ct q).getD 5 [])

/-! ### soundness -/

theorem eval_pc (y : Nat → ℝ) (c : Int) : Poly.eval y (pc_ c) = c := by simp [pc_, Poly.eval, monoEval]

theorem eval_pB (y : Nat → ℝ) : Poly.eval y pB = 1 + y 0 := by simp [pB, Poly.eval, monoEval]
theorem eval_pC (y : Nat → ℝ) : Poly.eval y pC = 1 + y 1 := by simp [pC, Poly.eval, monoEval]
theorem eval_pMu (y : Nat → ℝ) : Poly.eval y pMu = 7 + y 2 := by simp [pMu, Poly.eval, monoEval]
theorem eval_pDp (y : Nat → ℝ) : Poly.eval y pDp = y 3 := by simp [pDp, Poly.eval, monoEval]

theorem eval_pD2 (y : Nat → ℝ) : Poly.eval y pD2 =
    (8 + y 2) * ((1 + y 0) * (1 + y 1) + 2 * (1 + y 0) - 2) + 2 * ((1 + y 0) * (1 + y 1)) + y 3 := by
  simp only [pD2, Poly.eval_merge, Poly.eval_mul, eval_pMu, eval_pc, eval_pB, eval_pC, eval_pDp]; push_cast; ring

theorem eval_pW2 (y : Nat → ℝ) : Poly.eval y pW2 = 2 * (7 + y 2) + Poly.eval y pD2 := by
  simp only [pW2, Poly.eval_merge, Poly.eval_mul, eval_pMu, eval_pc]; push_cast; ring

/-- the valuation of the test variables -/
noncomputable def yv (b c μ W : ℝ) : Nat → ℝ := fun i =>
  if i = 0 then b - 1 else if i = 1 then c - 1 else if i = 2 then μ - 7 else
  if i = 3 then 2 * (W - μ) - (μ + 1) * (b * c + 2 * b - 2) - 2 * b * c else 0

theorem toS_sound (b c μ W : ℝ) (k : Nat) (p : KPoly) (hp : PG S3 14 p) (hw : wdegOK k p = true) :
    Poly.eval (yv b c μ W) (toS k p) = 2 ^ k * kEval (tv b c W) p := by
  have hB : Poly.eval (yv b c μ W) pB = b := by rw [eval_pB]; simp [yv]
  have hC : Poly.eval (yv b c μ W) pC = c := by rw [eval_pC]; simp [yv]
  have hW : Poly.eval (yv b c μ W) pW2 = 2 * W := by
    rw [eval_pW2, eval_pD2]; simp [yv]; ring
  induction p with
  | nil => simp [toS, Poly.eval, kEval_nil]
  | cons t p ih =>
    have hp' : PG S3 14 p := fun t' ht' => hp t' (List.mem_cons_of_mem _ ht')
    simp only [wdegOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
    have ih' := ih hp' (by simpa [wdegOK] using hw.2)
    simp only [toS, List.foldr_cons] at ih' ⊢
    rw [Poly.eval_merge, ih', kEval_cons, keyEval_tv b c W 14 t.2 (hp t List.mem_cons_self)]
    simp only [Poly.eval_mul, eval_pc, eval_powP, hB, hC, hW]
    have h2 : (2 : ℝ) ^ k = 2 ^ (k - dig t.2 2) * 2 ^ dig t.2 2 := by
      rw [← pow_add, Nat.sub_add_cancel hw.1]
    push_cast; rw [h2, mul_pow]; ring

theorem yv_nonneg (b c μ W : ℝ) (hb : 1 ≤ b) (hc : 1 ≤ c) (hμ : 7 ≤ μ)
    (hR : (μ + 1) * (b * c + 2 * b - 2) + 2 * b * c ≤ 2 * (W - μ)) : ∀ i, 0 ≤ yv b c μ W i := by
  intro i; unfold yv
  split_ifs <;> linarith

/-- **soundness of the K row test**: k₁ ≥ 0 and |s_c| + |k₂| μ ≤ k₁ (W - μ) on the relaxed region -/
theorem kp_row_sound (sc k1 k2 : KPoly) (h1 : PG S3 14 sc) (h2 : PG S3 14 k1) (h3 : PG S3 14 k2)
    (h : kpOK sc k1 k2 = true) (b c μ W : ℝ) (hb : 1 ≤ b) (hc : 1 ≤ c) (hμ : 7 ≤ μ)
    (hR : (μ + 1) * (b * c + 2 * b - 2) + 2 * b * c ≤ 2 * (W - μ)) :
    0 ≤ kEval (tv b c W) k1 ∧
      |kEval (tv b c W) sc| + |kEval (tv b c W) k2| * μ ≤ kEval (tv b c W) k1 * (W - μ) := by
  have hy := yv_nonneg b c μ W hb hc hμ hR
  simp only [kpOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨w1, w2⟩, w3⟩, ht⟩ := h
  have hT := List.all_eq_true.1 ht
  have hk1 := hT (toS 3 k1) (by simp [kpTests])
  have hpp := hT (kpT sc k1 k2 1 1) (by simp [kpTests])
  have hpm := hT (kpT sc k1 k2 1 (-1)) (by simp [kpTests])
  have hmp := hT (kpT sc k1 k2 (-1) 1) (by simp [kpTests])
  have hmm := hT (kpT sc k1 k2 (-1) (-1)) (by simp [kpTests])
  have e1 := toS_sound b c μ W 3 k1 h2 w1
  have e2 := toS_sound b c μ W 4 k2 h3 w2
  have e3 := toS_sound b c μ W 4 sc h1 w3
  have hD : Poly.eval (yv b c μ W) pD2 = 2 * (W - μ) := by rw [eval_pD2]; simp [yv]; ring
  have hM : Poly.eval (yv b c μ W) pMu = μ := by rw [eval_pMu]; simp [yv]
  have ev : ∀ s1 s2 : Int, Poly.eval (yv b c μ W) (kpT sc k1 k2 s1 s2) =
      16 * (kEval (tv b c W) k1 * (W - μ) + s1 * kEval (tv b c W) k2 * μ + s2 * kEval (tv b c W) sc) := by
    intro s1 s2
    simp only [kpT, Poly.eval_merge, Poly.eval_mul, e1, e2, e3, hD, hM, eval_pc]; ring
  have q1 := Poly.eval_nonneg _ hy _ hpp; rw [ev] at q1
  have q2 := Poly.eval_nonneg _ hy _ hpm; rw [ev] at q2
  have q3 := Poly.eval_nonneg _ hy _ hmp; rw [ev] at q3
  have q4 := Poly.eval_nonneg _ hy _ hmm; rw [ev] at q4
  have q0 := Poly.eval_nonneg _ hy _ hk1; rw [e1] at q0
  push_cast at q1 q2 q3 q4
  refine ⟨by nlinarith, ?_⟩
  have hμ0 : 0 ≤ μ := by linarith
  rcases abs_cases (kEval (tv b c W) sc) with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
    rcases abs_cases (kEval (tv b c W) k2) with ⟨hk, _⟩ | ⟨hk, _⟩ <;> rw [hs, hk] <;> nlinarith

/-! ### pilot -/

theorem pilot : (List.range 10).all kclsOK = true := by decide +kernel

end EL.KPCov
