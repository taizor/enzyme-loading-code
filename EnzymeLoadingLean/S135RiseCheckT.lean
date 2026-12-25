/-
  Phase 42: the kernel checks of the rise letters, j - 1 even (728 middle letters, 219 of them rise), eight letters per
  theorem to keep the memory of the kernel small.
-/
import EnzymeLoadingLean.S135RiseDef

set_option Elab.async false

namespace EL.S135
open EL

def riseT (k : Nat) : Bool := (List.range' k 8).all (fun i => riseOK true (TierDB.midL.getD i []))

set_option maxRecDepth 100000 in
theorem riseT_0 : riseT 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_1 : riseT 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_2 : riseT 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_3 : riseT 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_4 : riseT 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_5 : riseT 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_6 : riseT 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_7 : riseT 56 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_8 : riseT 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_9 : riseT 72 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_10 : riseT 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_11 : riseT 88 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_12 : riseT 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_13 : riseT 104 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_14 : riseT 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_15 : riseT 120 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_16 : riseT 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_17 : riseT 136 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_18 : riseT 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_19 : riseT 152 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_20 : riseT 160 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_21 : riseT 168 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_22 : riseT 176 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_23 : riseT 184 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_24 : riseT 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_25 : riseT 200 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_26 : riseT 208 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_27 : riseT 216 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_28 : riseT 224 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_29 : riseT 232 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_30 : riseT 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_31 : riseT 248 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_32 : riseT 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_33 : riseT 264 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_34 : riseT 272 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_35 : riseT 280 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_36 : riseT 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_37 : riseT 296 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_38 : riseT 304 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_39 : riseT 312 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_40 : riseT 320 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_41 : riseT 328 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_42 : riseT 336 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_43 : riseT 344 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_44 : riseT 352 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_45 : riseT 360 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_46 : riseT 368 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_47 : riseT 376 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_48 : riseT 384 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_49 : riseT 392 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_50 : riseT 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_51 : riseT 408 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_52 : riseT 416 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_53 : riseT 424 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_54 : riseT 432 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_55 : riseT 440 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_56 : riseT 448 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_57 : riseT 456 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_58 : riseT 464 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_59 : riseT 472 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_60 : riseT 480 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_61 : riseT 488 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_62 : riseT 496 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_63 : riseT 504 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_64 : riseT 512 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_65 : riseT 520 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_66 : riseT 528 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_67 : riseT 536 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_68 : riseT 544 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_69 : riseT 552 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_70 : riseT 560 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_71 : riseT 568 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_72 : riseT 576 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_73 : riseT 584 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_74 : riseT 592 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_75 : riseT 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_76 : riseT 608 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_77 : riseT 616 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_78 : riseT 624 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_79 : riseT 632 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_80 : riseT 640 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_81 : riseT 648 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_82 : riseT 656 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_83 : riseT 664 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_84 : riseT 672 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_85 : riseT 680 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_86 : riseT 688 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_87 : riseT 696 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_88 : riseT 704 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_89 : riseT 712 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem riseT_90 : riseT 720 = true := by decide +kernel

theorem riseT_ok (i : Nat) (hi : i < 728) : riseOK true (TierDB.midL.getD i []) = true := by
  have h : ∀ k < 91, riseT (8 * k) = true := by
    intro k hk
    interval_cases k
    · exact riseT_0
    · exact riseT_1
    · exact riseT_2
    · exact riseT_3
    · exact riseT_4
    · exact riseT_5
    · exact riseT_6
    · exact riseT_7
    · exact riseT_8
    · exact riseT_9
    · exact riseT_10
    · exact riseT_11
    · exact riseT_12
    · exact riseT_13
    · exact riseT_14
    · exact riseT_15
    · exact riseT_16
    · exact riseT_17
    · exact riseT_18
    · exact riseT_19
    · exact riseT_20
    · exact riseT_21
    · exact riseT_22
    · exact riseT_23
    · exact riseT_24
    · exact riseT_25
    · exact riseT_26
    · exact riseT_27
    · exact riseT_28
    · exact riseT_29
    · exact riseT_30
    · exact riseT_31
    · exact riseT_32
    · exact riseT_33
    · exact riseT_34
    · exact riseT_35
    · exact riseT_36
    · exact riseT_37
    · exact riseT_38
    · exact riseT_39
    · exact riseT_40
    · exact riseT_41
    · exact riseT_42
    · exact riseT_43
    · exact riseT_44
    · exact riseT_45
    · exact riseT_46
    · exact riseT_47
    · exact riseT_48
    · exact riseT_49
    · exact riseT_50
    · exact riseT_51
    · exact riseT_52
    · exact riseT_53
    · exact riseT_54
    · exact riseT_55
    · exact riseT_56
    · exact riseT_57
    · exact riseT_58
    · exact riseT_59
    · exact riseT_60
    · exact riseT_61
    · exact riseT_62
    · exact riseT_63
    · exact riseT_64
    · exact riseT_65
    · exact riseT_66
    · exact riseT_67
    · exact riseT_68
    · exact riseT_69
    · exact riseT_70
    · exact riseT_71
    · exact riseT_72
    · exact riseT_73
    · exact riseT_74
    · exact riseT_75
    · exact riseT_76
    · exact riseT_77
    · exact riseT_78
    · exact riseT_79
    · exact riseT_80
    · exact riseT_81
    · exact riseT_82
    · exact riseT_83
    · exact riseT_84
    · exact riseT_85
    · exact riseT_86
    · exact riseT_87
    · exact riseT_88
    · exact riseT_89
    · exact riseT_90
  exact List.all_eq_true.1 (h (i / 8) (by omega)) i (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end EL.S135
