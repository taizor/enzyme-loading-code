/-
  Phase 42: the kernel checks of the rise letters, j - 1 odd (728 middle letters, 219 of them rise), eight letters per
  theorem to keep the memory of the kernel small.
-/
import EnzymeLoadingLean.S135RiseDef

set_option Elab.async false

namespace EL.S135
open EL

def riseF (k : Nat) : Bool := (List.range' k 8).all (fun i => riseOK false (TierDB.midL.getD i []))

set_option maxRecDepth 100000 in
theorem riseF_0 : riseF 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_1 : riseF 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_2 : riseF 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_3 : riseF 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_4 : riseF 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_5 : riseF 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_6 : riseF 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_7 : riseF 56 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_8 : riseF 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_9 : riseF 72 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_10 : riseF 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_11 : riseF 88 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_12 : riseF 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_13 : riseF 104 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_14 : riseF 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_15 : riseF 120 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_16 : riseF 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_17 : riseF 136 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_18 : riseF 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_19 : riseF 152 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_20 : riseF 160 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_21 : riseF 168 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_22 : riseF 176 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_23 : riseF 184 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_24 : riseF 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_25 : riseF 200 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_26 : riseF 208 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_27 : riseF 216 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_28 : riseF 224 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_29 : riseF 232 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_30 : riseF 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_31 : riseF 248 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_32 : riseF 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_33 : riseF 264 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_34 : riseF 272 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_35 : riseF 280 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_36 : riseF 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_37 : riseF 296 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_38 : riseF 304 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_39 : riseF 312 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_40 : riseF 320 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_41 : riseF 328 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_42 : riseF 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_43 : riseF 344 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_44 : riseF 352 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_45 : riseF 360 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_46 : riseF 368 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_47 : riseF 376 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_48 : riseF 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_49 : riseF 392 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_50 : riseF 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_51 : riseF 408 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_52 : riseF 416 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_53 : riseF 424 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_54 : riseF 432 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_55 : riseF 440 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_56 : riseF 448 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_57 : riseF 456 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_58 : riseF 464 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_59 : riseF 472 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_60 : riseF 480 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_61 : riseF 488 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_62 : riseF 496 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_63 : riseF 504 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_64 : riseF 512 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_65 : riseF 520 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_66 : riseF 528 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_67 : riseF 536 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_68 : riseF 544 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_69 : riseF 552 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_70 : riseF 560 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_71 : riseF 568 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_72 : riseF 576 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_73 : riseF 584 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_74 : riseF 592 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_75 : riseF 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_76 : riseF 608 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_77 : riseF 616 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_78 : riseF 624 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_79 : riseF 632 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_80 : riseF 640 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_81 : riseF 648 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_82 : riseF 656 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_83 : riseF 664 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_84 : riseF 672 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_85 : riseF 680 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_86 : riseF 688 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_87 : riseF 696 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_88 : riseF 704 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_89 : riseF 712 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseF_90 : riseF 720 = true := by decide +kernel

theorem riseF_ok (i : Nat) (hi : i < 728) : riseOK false (TierDB.midL.getD i []) = true := by
  have h : ∀ k < 91, riseF (8 * k) = true := by
    intro k hk
    interval_cases k
    · exact riseF_0
    · exact riseF_1
    · exact riseF_2
    · exact riseF_3
    · exact riseF_4
    · exact riseF_5
    · exact riseF_6
    · exact riseF_7
    · exact riseF_8
    · exact riseF_9
    · exact riseF_10
    · exact riseF_11
    · exact riseF_12
    · exact riseF_13
    · exact riseF_14
    · exact riseF_15
    · exact riseF_16
    · exact riseF_17
    · exact riseF_18
    · exact riseF_19
    · exact riseF_20
    · exact riseF_21
    · exact riseF_22
    · exact riseF_23
    · exact riseF_24
    · exact riseF_25
    · exact riseF_26
    · exact riseF_27
    · exact riseF_28
    · exact riseF_29
    · exact riseF_30
    · exact riseF_31
    · exact riseF_32
    · exact riseF_33
    · exact riseF_34
    · exact riseF_35
    · exact riseF_36
    · exact riseF_37
    · exact riseF_38
    · exact riseF_39
    · exact riseF_40
    · exact riseF_41
    · exact riseF_42
    · exact riseF_43
    · exact riseF_44
    · exact riseF_45
    · exact riseF_46
    · exact riseF_47
    · exact riseF_48
    · exact riseF_49
    · exact riseF_50
    · exact riseF_51
    · exact riseF_52
    · exact riseF_53
    · exact riseF_54
    · exact riseF_55
    · exact riseF_56
    · exact riseF_57
    · exact riseF_58
    · exact riseF_59
    · exact riseF_60
    · exact riseF_61
    · exact riseF_62
    · exact riseF_63
    · exact riseF_64
    · exact riseF_65
    · exact riseF_66
    · exact riseF_67
    · exact riseF_68
    · exact riseF_69
    · exact riseF_70
    · exact riseF_71
    · exact riseF_72
    · exact riseF_73
    · exact riseF_74
    · exact riseF_75
    · exact riseF_76
    · exact riseF_77
    · exact riseF_78
    · exact riseF_79
    · exact riseF_80
    · exact riseF_81
    · exact riseF_82
    · exact riseF_83
    · exact riseF_84
    · exact riseF_85
    · exact riseF_86
    · exact riseF_87
    · exact riseF_88
    · exact riseF_89
    · exact riseF_90
  exact List.all_eq_true.1 (h (i / 8) (by omega)) i (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end EL.S135
