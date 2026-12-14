/-
  Theorem S88, condition (C1) for one U part (v2.31, certificates/s88_cert.json.gz, mode base), kernel-checked.
  The selected U part is the key in converter/SELECTED_KEY.txt; its multipliers are in S88UPartData.lean.
  What is proved: for both parities of T and all 8 sided pieces, the target sf - bnd is >= 0 at every point with
  nonnegative region variables where the constraints G (Theorem 25 forms) and the piece constraints are >= 0.
  What is NOT proved here: that G >= 0 holds for W >= W* (S113-WSTAR), the piece bounds (PREM-SIDED, DIAG), the
  coverage of the U parts, and the rest of Theorem S88 / S151.  These are hypotheses or outside this file.
-/
import EnzymeLoadingLean.S88UPartData

namespace EL.S88

set_option maxRecDepth 200000

/-- the certificate for parity `todd` and piece `k`: target and hypotheses from the hand transcription `stmt`,
multipliers from the converter. -/
def cert (todd : Bool) (k : Nat) : Cert :=
  { target := (stmt uKey todd k).1, base := (stmt uKey todd k).2, den := (mults todd k).1, mult := (mults todd k).2 }

theorem chk_f0 : (cert false 0).check = true := by decide +kernel
theorem chk_f1 : (cert false 1).check = true := by decide +kernel
theorem chk_f2 : (cert false 2).check = true := by decide +kernel
theorem chk_f3 : (cert false 3).check = true := by decide +kernel
theorem chk_f4 : (cert false 4).check = true := by decide +kernel
theorem chk_f5 : (cert false 5).check = true := by decide +kernel
theorem chk_f6 : (cert false 6).check = true := by decide +kernel
theorem chk_f7 : (cert false 7).check = true := by decide +kernel
theorem chk_t0 : (cert true 0).check = true := by decide +kernel
theorem chk_t1 : (cert true 1).check = true := by decide +kernel
theorem chk_t2 : (cert true 2).check = true := by decide +kernel
theorem chk_t3 : (cert true 3).check = true := by decide +kernel
theorem chk_t4 : (cert true 4).check = true := by decide +kernel
theorem chk_t5 : (cert true 5).check = true := by decide +kernel
theorem chk_t6 : (cert true 6).check = true := by decide +kernel
theorem chk_t7 : (cert true 7).check = true := by decide +kernel

/-- **(C1) for the selected U part**, all pieces and both parities (certificate level; see the header). -/
theorem upart_C1 (todd : Bool) (k : Nat) (hk : k < 8) (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hB : ∀ g ∈ (stmt uKey todd k).2, 0 ≤ g.eval x) : 0 ≤ (stmt uKey todd k).1.eval x := by
  have hc : (cert todd k).check = true := by
    cases todd <;> interval_cases k
    exacts [chk_f0, chk_f1, chk_f2, chk_f3, chk_f4, chk_f5, chk_f6, chk_f7, chk_t0, chk_t1, chk_t2, chk_t3, chk_t4, chk_t5, chk_t6, chk_t7]
  exact Cert.sound (cert todd k) hc x hx hB

end EL.S88
