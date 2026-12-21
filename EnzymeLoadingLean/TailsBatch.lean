/-
  Phase 07 (D), split off in Phase 19: the 44 certified U parts of the Phase 02 batch as generator tails.
  * `tailHints`: the (rise, last) pairs of the 44 entries (untrusted, found by `findPair`);
  * `batch44_check`, `batch44_tail`: each of the 44 is the U part of an explicit generator tail (kernel).
-/
import EnzymeLoadingLean.Tails
import EnzymeLoadingLean.Batch.Coverage
import EnzymeLoadingLean.LetterGenCheck

namespace EL.Tails
open EL EL.S88 EL.Deriv EL.Cone EL.Words

/-- the (rise, last) pairs of the 44 entries of `EL.S88.Batch.allEntries` (untrusted; found by `findPair`) -/
def tailHints : List (Nat × Nat) := [(28, 168), (70, 247), (552, 252), (565, 180), (630, 180), (19, 256), (33, 249), (591, 171), (632, 250), (43, 176), (11, 176), (593, 181), (66, 255), (574, 256), (35, 248), (27, 171), (31, 246), (29, 174), (37, 250), (29, 168), (33, 250), (33, 246), (26, 174), (73, 247), (51, 181), (30, 168), (35, 246), (56, 246), (47, 168), (51, 175), (46, 165), (52, 165), (66, 179), (571, 181), (49, 181), (632, 247), (636, 247), (560, 181), (590, 181), (56, 248), (47, 182), (45, 170), (567, 254), (73, 254)]

theorem batch44_check : tailHints.length = 44 ∧
    (EL.S88.Batch.allEntries.zip tailHints).all (fun q => uMatch q.2.1 q.2.2 q.1.d) = true := by decide +kernel

/-- **BATCH44-TAIL-CONNECTION**: each of the 44 certified U parts is the U part of a generator tail -/
theorem batch44_tail : ∀ e ∈ EL.S88.Batch.allEntries, ∃ i j, isRise i = true ∧ isLastCol j = true ∧
    ∀ x : Nat → ℝ, Poly.eval x (uPart i j).1 = Poly.eval x e.d.sf ∧ Poly.eval x (uPart i j).2.1 = Poly.eval x e.d.s1 ∧
      Poly.eval x (uPart i j).2.2 = Poly.eval x e.d.s2 := by
  intro e he
  obtain ⟨hl, hc⟩ := batch44_check
  have hlen : EL.S88.Batch.allEntries.length = tailHints.length := by rw [hl, EL.S88.Batch.coverage_length]
  obtain ⟨q, hq⟩ := EL.LGen.exists_zip_left _ _ hlen e he
  have h1 : uMatch q.1 q.2 e.d = true := List.all_eq_true.1 hc (e, q) hq
  exact ⟨q.1, q.2, uMatch_sound q.1 q.2 e.d h1⟩

end EL.Tails
