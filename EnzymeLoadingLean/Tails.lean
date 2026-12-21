/-
  Phase 07 (D): generator tails of the class S88 (rise at tier L - 1) and their U parts.

  * a *rise generator* is a middle generator letter with an entry from level 1 to level 2 (two columns, Lemma S56);
    a *last column* is the column into the final state of a last generator letter from level 2;
  * the tail of (rise i at size b, last j at size c) is the 9-vector over the level-1 states
    t_x = Σ_{m at level 2} R_i(x, m)|_{n=b} · E_j(m, final)|_{n=c}; the gauge D cancels (D(m)² = 1, D = 1 on level 1);
  * its U part (s_f, s_1, s_2) = (t_f, t_e1, t_e2) is a polynomial in (a, b, c, W) = variables 0..3 (a unused), the
    variables of `EL.S88.UData`;
  * `rise_count`, `lastcol_count`: 144 rise generators and 33 last columns (GENERATOR-TAIL-ALIGNMENT, counts);
  * `U001_tail`, `batch44_tail`: the U part of U001 and of each of the 44 certified U parts of Phase 05 is the U part of
    an explicit generator tail (hints `tailHints` untrusted, every product recomputed by the kernel).
  Phase 19: the facts about the 44 batch entries (`tailHints`, `batch44_check`, `batch44_tail`) moved to TailsBatch,
  so that this file does not depend on the Phase 02 batch.
-/
import EnzymeLoadingLean.Words
import EnzymeLoadingLean.S88UPart

namespace EL.Tails
open EL EL.S88 EL.Deriv EL.Cone EL.Words

/-- n → b (variable 1), W → variable 3 -/
def renR (p : Poly) : Poly := p.map (fun t => (t.1, trimZeros [0, t.2.getD 0 0, 0, t.2.getD 1 0]))
/-- n → c (variable 2), W → variable 3 -/
def renE (p : Poly) : Poly := p.map (fun t => (t.1, trimZeros [0, 0, t.2.getD 0 0, t.2.getD 1 0]))

def isRise (i : Nat) : Bool := ConeData.midGens.contains i && (letterOf 1 i).any (fun e => levN e.1 == 1 && levN e.2.1 == 2)
def isLastCol (j : Nat) : Bool := ConeData.lastGens.contains j && (letterOf 2 j).any (fun e => levN e.1 == 2 && e.2.1 == 19)

/-- the level-2 states -/
def lev2 : List Nat := [10, 11, 12, 13, 14, 15, 16, 17, 18]

/-- the tail component at the level-1 state x -/
def tailAt (i j x : Nat) : Poly :=
  lev2.foldr (fun m acc => Poly.mul (renR (entryP (letterOf 1 i) x m)) (renE (entryP (letterOf 2 j) m 19)) ++ acc) []

/-- the U part (s_f, s_1, s_2) of the tail -/
def uPart (i j : Nat) : Poly × Poly × Poly := (tailAt i j 1, tailAt i j 2, tailAt i j 3)

def uMatch (i j : Nat) (d : UData) : Bool :=
  isRise i && isLastCol j && same (uPart i j).1 d.sf && same (uPart i j).2.1 d.s1 && same (uPart i j).2.2 d.s2

theorem rise_count : ((List.range 728).filter isRise).length = 144 := by decide +kernel
theorem lastcol_count : ((List.range 271).filter isLastCol).length = 33 := by decide +kernel

/-! ### U001 and the 44 -/

/-- U001 as data (the polynomials of `uKey`) -/
def U001poly : UData :=
  ⟨(uKey (Expr.var 0) (Expr.var 1) (Expr.var 2) (Expr.var 3)).1.toPoly,
   (uKey (Expr.var 0) (Expr.var 1) (Expr.var 2) (Expr.var 3)).2.1.toPoly,
   (uKey (Expr.var 0) (Expr.var 1) (Expr.var 2) (Expr.var 3)).2.2.toPoly⟩

/-- hints (untrusted): the (rise, last) pair of U001 and of the 44 entries, found by `findPair` -/
def findPair (d : UData) : Option (Nat × Nat) :=
  let R := (List.range 728).filter isRise
  let E := (List.range 271).filter isLastCol
  (R.flatMap (fun i => E.map (fun j => (i, j)))).find? (fun q => uMatch q.1 q.2 d)

/-- **U001-TAIL-CONNECTION**: the U part of U001 is the U part of the tail (rise mid-028, last last-168) -/
theorem U001_tail : uMatch 28 168 U001poly = true := by decide +kernel

theorem uMatch_sound (i j : Nat) (d : UData) (h : uMatch i j d = true) :
    isRise i = true ∧ isLastCol j = true ∧ ∀ x : Nat → ℝ, Poly.eval x (uPart i j).1 = Poly.eval x d.sf ∧
      Poly.eval x (uPart i j).2.1 = Poly.eval x d.s1 ∧ Poly.eval x (uPart i j).2.2 = Poly.eval x d.s2 := by
  simp only [uMatch, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, fun x => ⟨same_sound x _ _ h3, same_sound x _ _ h4, same_sound x _ _ h5⟩⟩

/-- **U001 as a generator tail** (values at every point, in the variables (a, b, c, W)) -/
theorem U001_tail_eval (x : Nat → ℝ) :
    Poly.eval x (uPart 28 168).1 = (uKey (Expr.var 0) (Expr.var 1) (Expr.var 2) (Expr.var 3)).1.eval x ∧
    Poly.eval x (uPart 28 168).2.1 = (uKey (Expr.var 0) (Expr.var 1) (Expr.var 2) (Expr.var 3)).2.1.eval x ∧
    Poly.eval x (uPart 28 168).2.2 = (uKey (Expr.var 0) (Expr.var 1) (Expr.var 2) (Expr.var 3)).2.2.eval x := by
  obtain ⟨-, -, h⟩ := uMatch_sound _ _ _ U001_tail
  obtain ⟨e1, e2, e3⟩ := h x
  simp only [U001poly, Expr.eval_toPoly] at e1 e2 e3
  exact ⟨e1, e2, e3⟩

end EL.Tails
