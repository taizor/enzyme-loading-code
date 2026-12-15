/- Phase 08 (C): kernel checks of the tail set (TailRows) -/
import EnzymeLoadingLean.TailCov

namespace EL.TailCov

theorem rows_0 : (List.range' 0 8).all rowOK = true := by decide +kernel
theorem rows_1 : (List.range' 8 8).all rowOK = true := by decide +kernel
theorem rows_2 : (List.range' 16 8).all rowOK = true := by decide +kernel
theorem rows_3 : (List.range' 24 8).all rowOK = true := by decide +kernel
theorem rows_4 : (List.range' 32 8).all rowOK = true := by decide +kernel
theorem rows_5 : (List.range' 40 8).all rowOK = true := by decide +kernel
theorem rows_6 : (List.range' 48 8).all rowOK = true := by decide +kernel
theorem rows_7 : (List.range' 56 8).all rowOK = true := by decide +kernel
theorem rows_8 : (List.range' 64 8).all rowOK = true := by decide +kernel
theorem rows_9 : (List.range' 72 8).all rowOK = true := by decide +kernel
theorem rows_10 : (List.range' 80 8).all rowOK = true := by decide +kernel
theorem rows_11 : (List.range' 88 8).all rowOK = true := by decide +kernel
theorem rows_12 : (List.range' 96 8).all rowOK = true := by decide +kernel
theorem rows_13 : (List.range' 104 8).all rowOK = true := by decide +kernel
theorem rows_14 : (List.range' 112 8).all rowOK = true := by decide +kernel
theorem rows_15 : (List.range' 120 8).all rowOK = true := by decide +kernel
theorem rows_16 : (List.range' 128 8).all rowOK = true := by decide +kernel
theorem rows_17 : (List.range' 136 8).all rowOK = true := by decide +kernel

end EL.TailCov
