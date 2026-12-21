-- Positive (Phase 20): the mirror symmetry of the U obligation: (C1) of a class gives (C1) of its mirror class.
import EnzymeLoadingLean.UMirror
open EL EL.S88Asm
example (n : ℕ → ℝ) (W : ℝ) (m : ℕ) (u v : Nat) (h : EL.UMirror.mirOK u v = true) (hu : C1U n W m u) :
    C1U n W m v := EL.UMirror.C1U_mirror n W m u v h hu
example : EL.UMirror.mirOK 67 91 = true ∧ EL.UMirror.mirOK 91 67 = true := by decide +kernel
