/-
  Phase 20: **mirror symmetry of the U obligation.**

  The reachable U ratios are mirror symmetric: (y₁, y₂) ∈ H_t ⇒ (y₂, y₁) ∈ H_t (`EL.S64.Ht_mirror`, the letter set is
  closed under exchanging the two offsets).  So if the U part of the class v is the U part of u with s₁ and s₂
  exchanged, (C1) for u gives (C1) for v (`C1U_mirror`).  The U parts of the 1,716 classes are closed under this
  exchange (an involution σ with 158 fixed classes, `mirOK` checks a pair by equality of the packed polynomials), so
  (C1) is needed for one class of each pair only.
-/
import EnzymeLoadingLean.S88Asm
import EnzymeLoadingLean.Sided

namespace EL.UMirror
open EL EL.S88 EL.TailCov EL.S88Asm EL.S64 EL.Path EL.Deriv

/-- the U part of the class v is the U part of u with s₁ and s₂ exchanged (equality of the packed polynomials) -/
def mirOK (u v : Nat) : Bool :=
  (ct (gd TailData.uRepC v 0)).getD 0 [] == (ct (gd TailData.uRepC u 0)).getD 0 [] &&
  (ct (gd TailData.uRepC v 0)).getD 1 [] == (ct (gd TailData.uRepC u 0)).getD 2 [] &&
  (ct (gd TailData.uRepC v 0)).getD 2 [] == (ct (gd TailData.uRepC u 0)).getD 1 []

/-- **MIRROR**: (C1) of u gives (C1) of its mirror class v -/
theorem C1U_mirror (n : ℕ → ℝ) (W : ℝ) (m : ℕ) (u v : Nat) (h : mirOK u v = true) (hu : C1U n W m u) :
    C1U n W m v := by
  intro y hy
  simp only [mirOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨e0, e1⟩, e2⟩ := h
  have hy' : (y.2, y.1) ∈ Horig n W (m + 1) := by
    rw [Horig_eq] at hy ⊢; exact Ht_mirror n _ y hy
  have := hu _ hy'
  rw [e0, e1, e2]
  simp only at this
  linarith

end EL.UMirror
