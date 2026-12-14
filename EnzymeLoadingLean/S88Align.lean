/-
  Alignment cross-check: the hand transcription `stmt` (S88Forms.lean) equals, as polynomials, the target and
  constraints computed by the v2.31 verifier library review/lib/uparts.py (S88PyPolys.lean, generated).
-/
import EnzymeLoadingLean.S88UPartData
import EnzymeLoadingLean.S88PyPolys

namespace EL.S88

set_option maxRecDepth 200000

/-- normalize a list of terms in any order (sorted merge of singletons) -/
def normP (p : Poly) : Poly := p.foldr (fun t acc => merge [t] acc) []

theorem Poly.eval_normP (x : Nat → ℝ) (p : Poly) : Poly.eval x (normP p) = Poly.eval x p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨c, e⟩ := t
    simp only [normP, List.foldr_cons] at ih ⊢
    rw [Poly.eval_merge, ih]; simp [Poly.eval]

/-- `e` and the polynomial `p` agree: e - p normalizes to zero -/
def samePoly (e : Expr) (p : Poly) : Bool := allZero (merge e.toPoly (mulTerm (-1) [] (normP p)))

theorem samePoly_sound (e : Expr) (p : Poly) (h : samePoly e p = true) (x : Nat → ℝ) : e.eval x = Poly.eval x p := by
  have := Poly.eval_zero_of_allZero x _ h
  rw [Poly.eval_merge, Poly.eval_mulTerm, Poly.eval_normP, Expr.eval_toPoly] at this
  simp only [monoEval, Int.cast_neg, Int.cast_one] at this; linarith

def sameList : List Expr → List Poly → Bool
  | [], [] => true
  | e :: es, p :: ps => samePoly e p && sameList es ps
  | _, _ => false

/-- the constraints G of the hand transcription (parity todd) -/
def stmtG (todd : Bool) : List Expr := (forms (1 + A) (1 + B) (1 + C) todd).2.2.2.2

/-- the hypotheses of `stmt` are the 11 constraints G followed by the piece constraints -/
theorem stmt_base_take (u : Expr → Expr → Expr → Expr → Expr × Expr × Expr) (todd : Bool) (k : Nat) :
    (stmt u todd k).2.take 11 = stmtG todd := by
  cases todd <;> rfl

theorem alignG_f0 : samePoly ((stmtG false).getD 0 0) ((pyG false).getD 0 []) = true := by decide +kernel
theorem alignG_f1 : samePoly ((stmtG false).getD 1 0) ((pyG false).getD 1 []) = true := by decide +kernel
theorem alignG_f2 : samePoly ((stmtG false).getD 2 0) ((pyG false).getD 2 []) = true := by decide +kernel
theorem alignG_f3 : samePoly ((stmtG false).getD 3 0) ((pyG false).getD 3 []) = true := by decide +kernel
theorem alignG_f4 : samePoly ((stmtG false).getD 4 0) ((pyG false).getD 4 []) = true := by decide +kernel
theorem alignG_f5 : samePoly ((stmtG false).getD 5 0) ((pyG false).getD 5 []) = true := by decide +kernel
theorem alignG_f6 : samePoly ((stmtG false).getD 6 0) ((pyG false).getD 6 []) = true := by decide +kernel
theorem alignG_f7 : samePoly ((stmtG false).getD 7 0) ((pyG false).getD 7 []) = true := by decide +kernel
theorem alignG_f8 : samePoly ((stmtG false).getD 8 0) ((pyG false).getD 8 []) = true := by decide +kernel
theorem alignG_f9 : samePoly ((stmtG false).getD 9 0) ((pyG false).getD 9 []) = true := by decide +kernel
theorem alignG_f10 : samePoly ((stmtG false).getD 10 0) ((pyG false).getD 10 []) = true := by decide +kernel
theorem alignG_t0 : samePoly ((stmtG true).getD 0 0) ((pyG true).getD 0 []) = true := by decide +kernel
theorem alignG_t1 : samePoly ((stmtG true).getD 1 0) ((pyG true).getD 1 []) = true := by decide +kernel
theorem alignG_t2 : samePoly ((stmtG true).getD 2 0) ((pyG true).getD 2 []) = true := by decide +kernel
theorem alignG_t3 : samePoly ((stmtG true).getD 3 0) ((pyG true).getD 3 []) = true := by decide +kernel
theorem alignG_t4 : samePoly ((stmtG true).getD 4 0) ((pyG true).getD 4 []) = true := by decide +kernel
theorem alignG_t5 : samePoly ((stmtG true).getD 5 0) ((pyG true).getD 5 []) = true := by decide +kernel
theorem alignG_t6 : samePoly ((stmtG true).getD 6 0) ((pyG true).getD 6 []) = true := by decide +kernel
theorem alignG_t7 : samePoly ((stmtG true).getD 7 0) ((pyG true).getD 7 []) = true := by decide +kernel
theorem alignG_t8 : samePoly ((stmtG true).getD 8 0) ((pyG true).getD 8 []) = true := by decide +kernel
theorem alignG_t9 : samePoly ((stmtG true).getD 9 0) ((pyG true).getD 9 []) = true := by decide +kernel
theorem alignG_t10 : samePoly ((stmtG true).getD 10 0) ((pyG true).getD 10 []) = true := by decide +kernel
theorem alignG_len : (stmtG false).length = 11 ∧ (stmtG true).length = 11 ∧ (pyG false).length = 11 ∧ (pyG true).length = 11 := by decide +kernel
theorem alignT_f0 : samePoly (stmt uKey false 0).1 (pyPiece false 0).1 = true := by decide +kernel
theorem alignP_f0 : sameList ((stmt uKey false 0).2.drop 11) (pyPiece false 0).2 = true := by decide +kernel
theorem alignT_f1 : samePoly (stmt uKey false 1).1 (pyPiece false 1).1 = true := by decide +kernel
theorem alignP_f1 : sameList ((stmt uKey false 1).2.drop 11) (pyPiece false 1).2 = true := by decide +kernel
theorem alignT_f2 : samePoly (stmt uKey false 2).1 (pyPiece false 2).1 = true := by decide +kernel
theorem alignP_f2 : sameList ((stmt uKey false 2).2.drop 11) (pyPiece false 2).2 = true := by decide +kernel
theorem alignT_f3 : samePoly (stmt uKey false 3).1 (pyPiece false 3).1 = true := by decide +kernel
theorem alignP_f3 : sameList ((stmt uKey false 3).2.drop 11) (pyPiece false 3).2 = true := by decide +kernel
theorem alignT_f4 : samePoly (stmt uKey false 4).1 (pyPiece false 4).1 = true := by decide +kernel
theorem alignP_f4 : sameList ((stmt uKey false 4).2.drop 11) (pyPiece false 4).2 = true := by decide +kernel
theorem alignT_f5 : samePoly (stmt uKey false 5).1 (pyPiece false 5).1 = true := by decide +kernel
theorem alignP_f5 : sameList ((stmt uKey false 5).2.drop 11) (pyPiece false 5).2 = true := by decide +kernel
theorem alignT_f6 : samePoly (stmt uKey false 6).1 (pyPiece false 6).1 = true := by decide +kernel
theorem alignP_f6 : sameList ((stmt uKey false 6).2.drop 11) (pyPiece false 6).2 = true := by decide +kernel
theorem alignT_f7 : samePoly (stmt uKey false 7).1 (pyPiece false 7).1 = true := by decide +kernel
theorem alignP_f7 : sameList ((stmt uKey false 7).2.drop 11) (pyPiece false 7).2 = true := by decide +kernel
theorem alignT_t0 : samePoly (stmt uKey true 0).1 (pyPiece true 0).1 = true := by decide +kernel
theorem alignP_t0 : sameList ((stmt uKey true 0).2.drop 11) (pyPiece true 0).2 = true := by decide +kernel
theorem alignT_t1 : samePoly (stmt uKey true 1).1 (pyPiece true 1).1 = true := by decide +kernel
theorem alignP_t1 : sameList ((stmt uKey true 1).2.drop 11) (pyPiece true 1).2 = true := by decide +kernel
theorem alignT_t2 : samePoly (stmt uKey true 2).1 (pyPiece true 2).1 = true := by decide +kernel
theorem alignP_t2 : sameList ((stmt uKey true 2).2.drop 11) (pyPiece true 2).2 = true := by decide +kernel
theorem alignT_t3 : samePoly (stmt uKey true 3).1 (pyPiece true 3).1 = true := by decide +kernel
theorem alignP_t3 : sameList ((stmt uKey true 3).2.drop 11) (pyPiece true 3).2 = true := by decide +kernel
theorem alignT_t4 : samePoly (stmt uKey true 4).1 (pyPiece true 4).1 = true := by decide +kernel
theorem alignP_t4 : sameList ((stmt uKey true 4).2.drop 11) (pyPiece true 4).2 = true := by decide +kernel
theorem alignT_t5 : samePoly (stmt uKey true 5).1 (pyPiece true 5).1 = true := by decide +kernel
theorem alignP_t5 : sameList ((stmt uKey true 5).2.drop 11) (pyPiece true 5).2 = true := by decide +kernel
theorem alignT_t6 : samePoly (stmt uKey true 6).1 (pyPiece true 6).1 = true := by decide +kernel
theorem alignP_t6 : sameList ((stmt uKey true 6).2.drop 11) (pyPiece true 6).2 = true := by decide +kernel
theorem alignT_t7 : samePoly (stmt uKey true 7).1 (pyPiece true 7).1 = true := by decide +kernel
theorem alignP_t7 : sameList ((stmt uKey true 7).2.drop 11) (pyPiece true 7).2 = true := by decide +kernel

end EL.S88
