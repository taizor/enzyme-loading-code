-- Phase 09: hint generators (run with `lake env lean`); the hints are pasted into PrefixKP.lean and U44.lean and checked by the kernel.
import EnzymeLoadingLean.TailSem
open EL EL.Tails EL.TailCov
def findRE (q : Nat × Nat) : Nat × Nat :=
  ((List.range 144).find? (fun r => riseL.getD r 0 == q.1) |>.getD 999, (List.range 33).find? (fun e => lastL.getD e 0 == q.2) |>.getD 999)
#eval toString (tailHints.map (fun q => let re := findRE q; (re, gd TailData.uOfC (pc re.1 re.2 - 1) 0)))
