-- Refutation (Phase 35): the lead check of the starts is not vacuous: for the start 17 the KU row does not satisfy
-- pt ≥ kt (it satisfies kt ≥ |pt|).
import EnzymeLoadingLean.S139Class
open EL.S139 EL.S91 EL.Kron
theorem refute : ¬ chkA (.add (fT 17 11) (negE (fT 17 10))) = true := by decide +kernel
