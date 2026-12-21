-- Fail-closed (Phase 20): the class 67 is not its own mirror (its mirror is 91).
import EnzymeLoadingLean.UMirror
example : EL.UMirror.mirOK 67 67 = true := by decide +kernel
