/-
  All statements of `Statement.lean` are proved.
-/
import EnzymeLoadingLean.Sharp
import EnzymeLoadingLean.Corollaries
import EnzymeLoadingLean.OneTier

open EL.Gen

/-- **the result of this development** -/
theorem EL.main : EL.Statement.All :=
  ⟨fun n hn h => EL.Gen.Theorem5 n hn h, fun _ _ _ _ _ _ _ W hW h1 h2 h3 => EL.Gen.Theorem7 W hW h1 h2 h3, Theorem18, Theorem19, Theorem20, Theorem21, TwoK.Theorem22, AllK.Theorem23, Theorem24, Theorem25⟩
