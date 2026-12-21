/-
  Phase 18 (Phase 20: mirror pairs, cover): assembly of the kernel checks of UConeChecks: all 18 triangles, all
  911 entries, the 767 mirror pairs and the cover.
-/
import EnzymeLoadingLean.UConeChecks

namespace EL.UCone

theorem tri_all : ∀ t < UConeData.nTri, tripleOK t = true := by
  intro t ht
  simp only [UConeData.nTri] at ht
  interval_cases t
  exacts [tri0, tri1, tri2, tri3, tri4, tri5, tri6, tri7, tri8, tri9, tri10, tri11, tri12, tri13, tri14, tri15, tri16, tri17]

theorem grp0_ok : UConeData.grp0.all entryOK = true := by
  simp only [UConeData.grp0, List.all_append, ent0_ok, ent1_ok, ent2_ok, ent3_ok, ent4_ok, ent5_ok, ent6_ok, ent7_ok, ent8_ok, ent9_ok, ent10_ok, ent11_ok, ent12_ok, ent13_ok, ent14_ok, ent15_ok, ent16_ok, ent17_ok, ent18_ok, ent19_ok, Bool.and_self]
theorem grp1_ok : UConeData.grp1.all entryOK = true := by
  simp only [UConeData.grp1, List.all_append, ent20_ok, ent21_ok, ent22_ok, ent23_ok, ent24_ok, ent25_ok, ent26_ok, ent27_ok, ent28_ok, ent29_ok, ent30_ok, ent31_ok, ent32_ok, ent33_ok, ent34_ok, ent35_ok, ent36_ok, ent37_ok, ent38_ok, ent39_ok, Bool.and_self]
theorem grp2_ok : UConeData.grp2.all entryOK = true := by
  simp only [UConeData.grp2, List.all_append, ent40_ok, ent41_ok, ent42_ok, ent43_ok, ent44_ok, ent45_ok, ent46_ok, ent47_ok, ent48_ok, ent49_ok, ent50_ok, ent51_ok, ent52_ok, ent53_ok, ent54_ok, ent55_ok, ent56_ok, ent57_ok, ent58_ok, ent59_ok, Bool.and_self]
theorem grp3_ok : UConeData.grp3.all entryOK = true := by
  simp only [UConeData.grp3, List.all_append, ent60_ok, ent61_ok, ent62_ok, ent63_ok, ent64_ok, ent65_ok, ent66_ok, ent67_ok, ent68_ok, ent69_ok, ent70_ok, ent71_ok, ent72_ok, ent73_ok, ent74_ok, ent75_ok, ent76_ok, ent77_ok, ent78_ok, ent79_ok, Bool.and_self]
theorem grp4_ok : UConeData.grp4.all entryOK = true := by
  simp only [UConeData.grp4, List.all_append, ent80_ok, ent81_ok, ent82_ok, ent83_ok, ent84_ok, ent85_ok, ent86_ok, ent87_ok, ent88_ok, ent89_ok, ent90_ok, ent91_ok, ent92_ok, ent93_ok, ent94_ok, ent95_ok, ent96_ok, ent97_ok, ent98_ok, ent99_ok, Bool.and_self]
theorem grp5_ok : UConeData.grp5.all entryOK = true := by
  simp only [UConeData.grp5, List.all_append, ent100_ok, ent101_ok, ent102_ok, ent103_ok, ent104_ok, ent105_ok, ent106_ok, ent107_ok, ent108_ok, ent109_ok, ent110_ok, ent111_ok, ent112_ok, ent113_ok, ent114_ok, ent115_ok, ent116_ok, ent117_ok, ent118_ok, ent119_ok, Bool.and_self]
theorem grp6_ok : UConeData.grp6.all entryOK = true := by
  simp only [UConeData.grp6, List.all_append, ent120_ok, ent121_ok, ent122_ok, ent123_ok, ent124_ok, ent125_ok, ent126_ok, ent127_ok, ent128_ok, ent129_ok, ent130_ok, ent131_ok, ent132_ok, ent133_ok, ent134_ok, ent135_ok, ent136_ok, ent137_ok, ent138_ok, ent139_ok, Bool.and_self]
theorem grp7_ok : UConeData.grp7.all entryOK = true := by
  simp only [UConeData.grp7, List.all_append, ent140_ok, ent141_ok, ent142_ok, ent143_ok, ent144_ok, ent145_ok, ent146_ok, ent147_ok, ent148_ok, ent149_ok, ent150_ok, ent151_ok, ent152_ok, ent153_ok, ent154_ok, ent155_ok, ent156_ok, ent157_ok, ent158_ok, ent159_ok, Bool.and_self]
theorem grp8_ok : UConeData.grp8.all entryOK = true := by
  simp only [UConeData.grp8, List.all_append, ent160_ok, ent161_ok, ent162_ok, ent163_ok, ent164_ok, ent165_ok, ent166_ok, ent167_ok, ent168_ok, ent169_ok, ent170_ok, ent171_ok, ent172_ok, ent173_ok, ent174_ok, ent175_ok, ent176_ok, ent177_ok, ent178_ok, ent179_ok, Bool.and_self]
theorem grp9_ok : UConeData.grp9.all entryOK = true := by
  simp only [UConeData.grp9, List.all_append, ent180_ok, ent181_ok, ent182_ok, Bool.and_self]

theorem mir_all : UConeData.mirPairs.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by
  simp only [UConeData.mirPairs, List.all_append, mirC0, mirC1, mirC2, mirC3, mirC4, mirC5, mirC6, mirC7, mirC8, mirC9, mirC10, mirC11, mirC12, mirC13, mirC14, mirC15, mirC16, mirC17, mirC18, mirC19, Bool.and_self]

theorem cov_all (u : Nat) (hu : u < 1716) : covP u = true := by
  have h : (List.range' 0 100 ++ List.range' 100 100 ++ List.range' 200 100 ++ List.range' 300 100 ++ List.range' 400 100 ++ List.range' 500 100 ++ List.range' 600 100 ++ List.range' 700 100 ++ List.range' 800 100 ++ List.range' 900 100 ++ List.range' 1000 100 ++ List.range' 1100 100 ++ List.range' 1200 100 ++ List.range' 1300 100 ++ List.range' 1400 100 ++ List.range' 1500 100 ++ List.range' 1600 100 ++ List.range' 1700 16).all covP = true := by
    simp only [List.all_append, covC0, covC1, covC2, covC3, covC4, covC5, covC6, covC7, covC8, covC9, covC10, covC11, covC12, covC13, covC14, covC15, covC16, covC17, Bool.and_self]
  exact List.all_eq_true.1 h u (by simp only [List.mem_append, List.mem_range'_1]; omega)

theorem ent_all : UConeData.allEntries.all entryOK = true := by
  simp only [UConeData.allEntries, List.all_append, grp0_ok, grp1_ok, grp2_ok, grp3_ok, grp4_ok, grp5_ok, grp6_ok, grp7_ok, grp8_ok, grp9_ok, Bool.and_self]

end EL.UCone
