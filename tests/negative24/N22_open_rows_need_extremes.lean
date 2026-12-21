-- Fail-closed (Phase 24): the certificates alone do not cover the open start rows of level 1; the extreme rows
-- are tested directly.
import EnzymeLoadingLean.Short3OK
open EL.Short
example : (shiftG 1 1).all (fun g => rowCerts.any (fun c => c.1 == 1 && c.2.1 == g && rowCertOK c)) = true := by
  decide +kernel
