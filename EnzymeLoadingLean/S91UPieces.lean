/-
  Phase 28: the kernel checks of the U triangles, the pieces, the zero numerators, the U blocks and the pieces route.
-/
import EnzymeLoadingLean.S91UDef

set_option Elab.async false

namespace EL.S91
open EL EL.S88 EL.Deriv

set_option maxRecDepth 100000 in
theorem utri_all : (List.range S91UData.utris.length).all utriOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pieces_0 : (List.range 144).all (piecesOK 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pieces_1 : (List.range 144).all (piecesOK 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pieces_2 : (List.range 144).all (piecesOK 2) = true := by decide +kernel

theorem pieces_all (p r : Nat) (hp : p < 3) (hr : r < 144) : piecesOK p r = true := by
  have h : ∀ p < 3, (List.range 144).all (piecesOK p) = true := by
    intro p hp; interval_cases p
    · exact pieces_0
    · exact pieces_1
    · exact pieces_2
  exact List.all_eq_true.1 (h p hp) r (List.mem_range.2 hr)

set_option maxRecDepth 100000 in
theorem zero_0 : (List.range' 0 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_1 : (List.range' 33 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_2 : (List.range' 66 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_3 : (List.range' 99 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_4 : (List.range' 132 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_5 : (List.range' 165 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_6 : (List.range' 198 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_7 : (List.range' 231 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_8 : (List.range' 264 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_9 : (List.range' 297 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_10 : (List.range' 330 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_11 : (List.range' 363 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_12 : (List.range' 396 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_13 : (List.range' 429 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_14 : (List.range' 462 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_15 : (List.range' 495 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_16 : (List.range' 528 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_17 : (List.range' 561 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_18 : (List.range' 594 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_19 : (List.range' 627 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_20 : (List.range' 660 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_21 : (List.range' 693 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_22 : (List.range' 726 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_23 : (List.range' 759 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_24 : (List.range' 792 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_25 : (List.range' 825 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_26 : (List.range' 858 33).all zeroOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem zero_27 : (List.range' 891 33).all zeroOK = true := by decide +kernel

theorem zero_all (k : Nat) (hk : k < 924) : zeroOK k = true := by
  have key : ∀ s < 28, (List.range' (33 * s) 33).all zeroOK = true := by
    intro s hs
    interval_cases s
    · exact zero_0
    · exact zero_1
    · exact zero_2
    · exact zero_3
    · exact zero_4
    · exact zero_5
    · exact zero_6
    · exact zero_7
    · exact zero_8
    · exact zero_9
    · exact zero_10
    · exact zero_11
    · exact zero_12
    · exact zero_13
    · exact zero_14
    · exact zero_15
    · exact zero_16
    · exact zero_17
    · exact zero_18
    · exact zero_19
    · exact zero_20
    · exact zero_21
    · exact zero_22
    · exact zero_23
    · exact zero_24
    · exact zero_25
    · exact zero_26
    · exact zero_27
  have hs : k / 33 < 28 := by omega
  exact List.all_eq_true.1 (key (k / 33) hs) k (by simp only [List.mem_range'_1]; omega)

set_option maxRecDepth 100000 in
theorem urep_all : (List.range 144).all urepOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem route_all : (List.range 144).all tailsRoute = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lens : S91Data.memH.length = 924 ∧ S91UData.zH.length = 924 ∧ S91UData.excH.length = 144 := by decide +kernel

end EL.S91
