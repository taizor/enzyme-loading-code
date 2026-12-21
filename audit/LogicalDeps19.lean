/-
  Phase 19: the modules whose declarations the proof of S88 (`EL.S88Paper.S88`) actually uses (transitive closure of
  the constants of its statement and proof, by module), compared with its import closure by
  converter/closure_stats.py.  Output: audit/logical_deps_S88.log.
-/
import EnzymeLoadingLean.S88Paper
open Lean Elab Command

partial def collectConsts (env : Environment) (n : Name) : NameSet := Id.run do
  let mut st := #[n]; let mut s : NameSet := {}
  while !st.isEmpty do
    let c := st.back!; st := st.pop
    if s.contains c then continue
    s := s.insert c
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet.toList do
        if !s.contains d then st := st.push d
  return s

elab "#moddeps " id:ident : command => do
  let env ← getEnv
  let s := collectConsts env id.getId
  let mut mods : Std.HashMap Name Nat := {}
  for c in s.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := env.header.moduleNames[i.toNat]!
      mods := mods.insert m (mods.getD m 0 + 1)
  let l := (mods.toList.filter (fun p => p.1.getRoot == `EnzymeLoadingLean)).toArray.qsort (fun a b => a.1.toString < b.1.toString)
  for (m, k) in l do
    logInfo m!"{m} {k}"

#moddeps EL.S88Paper.S88
#moddeps EL.S88Paper.S88_class
