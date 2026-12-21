-- Fail-closed (Phase 20): the mirror check rejects a pair of unrelated classes (67 and 312).
import EnzymeLoadingLean.UMirror
example : EL.UMirror.mirOK 67 312 = true := by decide +kernel
