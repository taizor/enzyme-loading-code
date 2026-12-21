-- Fail-closed (Phase 19): the hint check of a base entry fails when the U class is changed (U043: tail (560, 181),
-- generator pair (82, 12), U class 871, i.e. index 870; 872 is rejected).
import EnzymeLoadingLean.UAlign
example : EL.U44.ok44 ((560, 181), ((82, 12), 872)) = true := by decide +kernel
