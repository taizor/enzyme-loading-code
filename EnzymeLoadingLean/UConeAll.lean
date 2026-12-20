/-
  Phase 18: assembly of the kernel checks of UConeChecks: all 30 triangles and all 1,664 entries.
-/
import EnzymeLoadingLean.UConeChecks

namespace EL.UCone

theorem tri_all : ∀ t < UConeData.nTri, tripleOK t = true := by
  intro t ht
  simp only [UConeData.nTri] at ht
  interval_cases t
  exacts [tri0, tri1, tri2, tri3, tri4, tri5, tri6, tri7, tri8, tri9, tri10, tri11, tri12, tri13, tri14, tri15, tri16, tri17, tri18, tri19, tri20, tri21, tri22, tri23, tri24, tri25, tri26, tri27, tri28, tri29]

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
  simp only [UConeData.grp9, List.all_append, ent180_ok, ent181_ok, ent182_ok, ent183_ok, ent184_ok, ent185_ok, ent186_ok, ent187_ok, ent188_ok, ent189_ok, ent190_ok, ent191_ok, ent192_ok, ent193_ok, ent194_ok, ent195_ok, ent196_ok, ent197_ok, ent198_ok, ent199_ok, Bool.and_self]
theorem grp10_ok : UConeData.grp10.all entryOK = true := by
  simp only [UConeData.grp10, List.all_append, ent200_ok, ent201_ok, ent202_ok, ent203_ok, ent204_ok, ent205_ok, ent206_ok, ent207_ok, ent208_ok, ent209_ok, ent210_ok, ent211_ok, ent212_ok, ent213_ok, ent214_ok, ent215_ok, ent216_ok, ent217_ok, ent218_ok, ent219_ok, Bool.and_self]
theorem grp11_ok : UConeData.grp11.all entryOK = true := by
  simp only [UConeData.grp11, List.all_append, ent220_ok, ent221_ok, ent222_ok, ent223_ok, ent224_ok, ent225_ok, ent226_ok, ent227_ok, ent228_ok, ent229_ok, ent230_ok, ent231_ok, ent232_ok, ent233_ok, ent234_ok, ent235_ok, ent236_ok, ent237_ok, ent238_ok, ent239_ok, Bool.and_self]
theorem grp12_ok : UConeData.grp12.all entryOK = true := by
  simp only [UConeData.grp12, List.all_append, ent240_ok, ent241_ok, ent242_ok, ent243_ok, ent244_ok, ent245_ok, ent246_ok, ent247_ok, ent248_ok, ent249_ok, ent250_ok, ent251_ok, ent252_ok, ent253_ok, ent254_ok, ent255_ok, ent256_ok, ent257_ok, ent258_ok, ent259_ok, Bool.and_self]
theorem grp13_ok : UConeData.grp13.all entryOK = true := by
  simp only [UConeData.grp13, List.all_append, ent260_ok, ent261_ok, ent262_ok, ent263_ok, ent264_ok, ent265_ok, ent266_ok, ent267_ok, ent268_ok, ent269_ok, ent270_ok, ent271_ok, ent272_ok, ent273_ok, ent274_ok, ent275_ok, ent276_ok, ent277_ok, ent278_ok, ent279_ok, Bool.and_self]
theorem grp14_ok : UConeData.grp14.all entryOK = true := by
  simp only [UConeData.grp14, List.all_append, ent280_ok, ent281_ok, ent282_ok, ent283_ok, ent284_ok, ent285_ok, ent286_ok, ent287_ok, ent288_ok, ent289_ok, ent290_ok, ent291_ok, ent292_ok, ent293_ok, ent294_ok, ent295_ok, ent296_ok, ent297_ok, ent298_ok, ent299_ok, Bool.and_self]
theorem grp15_ok : UConeData.grp15.all entryOK = true := by
  simp only [UConeData.grp15, List.all_append, ent300_ok, ent301_ok, ent302_ok, ent303_ok, ent304_ok, ent305_ok, ent306_ok, ent307_ok, ent308_ok, ent309_ok, ent310_ok, ent311_ok, ent312_ok, ent313_ok, ent314_ok, ent315_ok, ent316_ok, ent317_ok, ent318_ok, ent319_ok, Bool.and_self]
theorem grp16_ok : UConeData.grp16.all entryOK = true := by
  simp only [UConeData.grp16, List.all_append, ent320_ok, ent321_ok, ent322_ok, ent323_ok, ent324_ok, ent325_ok, ent326_ok, ent327_ok, ent328_ok, ent329_ok, ent330_ok, ent331_ok, ent332_ok, Bool.and_self]

theorem ent_all : UConeData.allEntries.all entryOK = true := by
  simp only [UConeData.allEntries, List.all_append, grp0_ok, grp1_ok, grp2_ok, grp3_ok, grp4_ok, grp5_ok, grp6_ok, grp7_ok, grp8_ok, grp9_ok, grp10_ok, grp11_ok, grp12_ok, grp13_ok, grp14_ok, grp15_ok, grp16_ok, Bool.and_self]

end EL.UCone
