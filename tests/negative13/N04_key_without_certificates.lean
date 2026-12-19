-- Fail-closed (Phase 13): a first-family key without any certificate is rejected.
import EnzymeLoadingLean.FFClass
open EL EL.FF EL.ULowM
example : ffKeyOK 474 [] [] [] [] [] (caseList.getD 0 (false, false, false, false)) = true := by decide +kernel
