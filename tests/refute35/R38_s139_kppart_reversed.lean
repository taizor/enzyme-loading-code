-- Refutation (Phase 35): the KPPART check of Proposition S139 is not vacuous: for the last generator 175 the reversed
-- inequality q_l2 - q_k ≥ 0 is rejected.
import EnzymeLoadingLean.S139Class
open EL.S139 EL.S91 EL.Kron
theorem refute : ¬ chkA (.add (gT 175 17) (negE (gT 175 18))) = true := by decide +kernel
