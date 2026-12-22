-- Refutation (Phase 29): the exceptional tails are needed: rise 73 routed with no exceptions is rejected (its tail
-- 66 uses a part whose triangle has a bad generator vertex with a nonzero Cramer numerator).
import EnzymeLoadingLean.S91UDef
open EL.S91 EL.Kron
set_option maxRecDepth 100000 in
theorem refute : ¬ walk (fun _ _ => true) (EL.S91UData.urepH.getD 73 []) (prowOf 73) EL.S91UData.pmemH
    EL.S91UData.zH [] 0 = true := by decide +kernel
