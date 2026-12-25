/-
  Theorem 25 and exactly what it needs.

  * `EL.Cascade.S151 : S151Statement cascade` (CascadeMain.lean): the stable sign at every positive steady state with all
    loadings <= 1/W*.
  * `EL.Cascade.S54 : S54Statement cascade` (Sharp.lean): for every lambda > 1/W* some positive steady state with all loadings
    <= lambda has the opposite sign.
  * `EL.Cascade.Theorem25` (Sharp.lean): both.

  `lake build EnzymeLoadingLean.Core` builds only the import closure of these files.
-/
import EnzymeLoadingLean.Sharp
import EnzymeLoadingLean.CascadeExists
