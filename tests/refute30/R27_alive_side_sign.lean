-- Refutation (Phase 30): the side test is not vacuous: minus the side expression k₁ Dz - k₂ Q of the coupled tail
-- (rise 18, s = 2, e = 8, K side) is rejected.
import EnzymeLoadingLean.S91AliveDef
open EL.S91 EL.Kron
theorem refute : ¬ chkA (negE (sideT 18 2 8 0 0 1)) = true := by decide +kernel
