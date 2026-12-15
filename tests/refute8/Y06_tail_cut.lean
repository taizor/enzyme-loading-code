-- Refutation (Phase 08, C1): the tail must end in the final state 19; cutting at state 18 gives a different tail for
-- the pair (0, 0) than its stored class tail.
import EnzymeLoadingLean.TailCov
open EL EL.LGen EL.TailCov EL.Tails
def tailBad (i j x : Nat) : KPoly :=
  lev2.foldr (fun m acc => kmerge (kmul (getK (relR i) x m) (getK (colE j) m 18)) acc) []
def tail9Bad (r e : Nat) : List KPoly := (List.range 9).map (fun x => tailBad (riseL.getD r 0) (lastL.getD e 0) (x + 1))
theorem refute : ¬ (tail9Bad 0 0 == ct (pc 0 0 - 1)) = true := by decide +kernel
