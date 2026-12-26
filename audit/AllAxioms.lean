/-
  Axiom audit of the whole development: every declaration of every module of `EnzymeLoadingLean` depends on at most
  propext, Classical.choice and Quot.sound.  The command fails otherwise.
-/
import EnzymeLoadingLean
open Lean Elab Command

/-- all constants on which the constants of `todo` depend, and the axioms among them -/
partial def walk (env : Environment) (todo : List Name) (seen : NameSet) (ax : List Name) : NameSet × List Name :=
  match todo with
  | [] => (seen, ax)
  | c :: rest =>
    if seen.contains c then walk env rest seen ax else
    match env.find? c with
    | none => walk env rest (seen.insert c) ax
    | some (.axiomInfo _) => walk env rest (seen.insert c) (c :: ax)
    | some ci =>
      let used := ci.type.getUsedConstants.toList ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD []
      let ind := match ci with
        | .inductInfo i => i.ctors
        | _ => []
      walk env (used ++ ind ++ rest) (seen.insert c) ax

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mine := env.constants.map₁.toList.filterMap (fun (c, _) =>
    match env.getModuleIdxFor? c with
    | some i => if (`EnzymeLoadingLean).isPrefixOf env.header.moduleNames[i.toNat]! then some c else none
    | none => none)
  let (seen, ax) := walk env mine {} []
  let bad := ax.filter (fun a => !allowed.contains a)
  if mine.length < 600 then throwError "only {mine.length} declarations found"
  if ax.length < 3 then throwError "the audit does not see the standard axioms: {ax}"
  if bad.length > 0 then throwError "forbidden axioms: {bad}"
  logInfo m!"{mine.length} declarations of this development, {seen.toList.length} with their dependencies; axioms used: {ax}"

#print axioms EL.Gen.Theorem5
#print axioms EL.Gen.Theorem7
#print axioms EL.Gen.Theorem18
#print axioms EL.Gen.Theorem19
#print axioms EL.Gen.Theorem20
#print axioms EL.Gen.Theorem21
#print axioms EL.Gen.TwoK.Theorem22
#print axioms EL.Gen.AllK.Theorem23
#print axioms EL.Gen.Theorem24
#print axioms EL.Gen.Theorem25
#print axioms EL.Gen.safe_of
#print axioms EL.Gen.unsafe_of
#print axioms EL.Gen.exists_state
#print axioms EL.Gen.cascade_own
