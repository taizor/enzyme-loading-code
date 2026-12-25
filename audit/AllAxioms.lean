/-
  Axiom audit of the whole development: every declaration of every module of `EnzymeLoadingLean` depends on at most
  propext, Classical.choice and Quot.sound.  The command fails otherwise.
-/
import EnzymeLoadingLean
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut st : CollectAxioms.State := {}
  for (c, _) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    unless (`EnzymeLoadingLean).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    n := n + 1
    let (_, st') := ((CollectAxioms.collect c).run env).run st
    let new := st'.axioms.filter (fun a => !allowed.contains a && !st.axioms.contains a)
    unless new.isEmpty do bad := bad.push (c, new)
    st := st'
  unless bad.isEmpty do throwError "forbidden axioms: {bad}"
  logInfo m!"{n} declarations checked; axioms used: {st.axioms}"

#print axioms EL.Cascade.Theorem25
#print axioms EL.Cascade.exists_state
