-- Refutation (Phase 29): the part-triangle membership test is not vacuous: part 0 of (s, e) = (0, 0) is rejected
-- in the part triangle of part 1 (wrong part), and in a part triangle of part 0 other than its own one.
import EnzymeLoadingLean.S91UDef
open EL.S91 EL.Kron
theorem refute : ¬ pmemOK1 0 0 0 ((EL.S91UData.pmemH.getD 0 []).getD 1 0) = true := by decide +kernel
