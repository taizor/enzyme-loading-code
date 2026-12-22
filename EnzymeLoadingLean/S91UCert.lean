/-
  Phase 28: the (C1) certificates of the 21 base U parts of the class that rises at L - 2 (about 45 s each).
-/
import EnzymeLoadingLean.S91UDef
import EnzymeLoadingLean.S91C1

set_option Elab.async false

namespace EL.S91
open EL EL.S88 EL.S91U EL.Deriv

/-- the U data of base part i -/
def bUd (i : Nat) : UData := S91U.bUs.getD i ⟨[], [], []⟩
def bCd (i : Nat) : List (Nat × List (Nat × Nat × Mono)) := S91U.bCs.getD i []

set_option maxRecDepth 100000 in
theorem cert_0 : S91U.certsOK (bUd 0) (bCd 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_1 : S91U.certsOK (bUd 1) (bCd 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_2 : S91U.certsOK (bUd 2) (bCd 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_3 : S91U.certsOK (bUd 3) (bCd 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_4 : S91U.certsOK (bUd 4) (bCd 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_5 : S91U.certsOK (bUd 5) (bCd 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_6 : S91U.certsOK (bUd 6) (bCd 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_7 : S91U.certsOK (bUd 7) (bCd 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_8 : S91U.certsOK (bUd 8) (bCd 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_9 : S91U.certsOK (bUd 9) (bCd 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_10 : S91U.certsOK (bUd 10) (bCd 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_11 : S91U.certsOK (bUd 11) (bCd 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_12 : S91U.certsOK (bUd 12) (bCd 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_13 : S91U.certsOK (bUd 13) (bCd 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_14 : S91U.certsOK (bUd 14) (bCd 14) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_15 : S91U.certsOK (bUd 15) (bCd 15) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_16 : S91U.certsOK (bUd 16) (bCd 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_17 : S91U.certsOK (bUd 17) (bCd 17) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_18 : S91U.certsOK (bUd 18) (bCd 18) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_19 : S91U.certsOK (bUd 19) (bCd 19) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cert_20 : S91U.certsOK (bUd 20) (bCd 20) = true := by decide +kernel

theorem cert_all (i : Nat) (hi : i < 21) : S91U.certsOK (bUd i) (bCd i) = true := by
  interval_cases i
  · exact cert_0
  · exact cert_1
  · exact cert_2
  · exact cert_3
  · exact cert_4
  · exact cert_5
  · exact cert_6
  · exact cert_7
  · exact cert_8
  · exact cert_9
  · exact cert_10
  · exact cert_11
  · exact cert_12
  · exact cert_13
  · exact cert_14
  · exact cert_15
  · exact cert_16
  · exact cert_17
  · exact cert_18
  · exact cert_19
  · exact cert_20

end EL.S91
