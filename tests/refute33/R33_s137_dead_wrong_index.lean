-- Refutation (Phase 33): the dead check of Proposition S137 is not vacuous: for the coupled generator 43 the larger U
-- component is state 2; with state 3 as the larger one the check s_f x - u_big z² ≥ 0, u_big ≥ u_small fails.
import EnzymeLoadingLean.S137Class
open EL.S92
theorem refute : ¬ deadOK1 43 3 = true := by decide +kernel
