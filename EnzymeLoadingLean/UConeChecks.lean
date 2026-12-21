/-
  Phase 18: the cone reduction of the S88 U parts, checked in the kernel (18 triangles, 911 entries in groups of five, 767 mirror pairs in groups of 40, the cover in
  groups of 100;
  elaboration is sequential so that one check at a time is in memory).
-/
import EnzymeLoadingLean.UCone
import EnzymeLoadingLean.UMirror

set_option Elab.async false
set_option maxRecDepth 100000

namespace EL.UCone

theorem tri0 : tripleOK 0 = true := by decide +kernel
theorem tri1 : tripleOK 1 = true := by decide +kernel
theorem tri2 : tripleOK 2 = true := by decide +kernel
theorem tri3 : tripleOK 3 = true := by decide +kernel
theorem tri4 : tripleOK 4 = true := by decide +kernel
theorem tri5 : tripleOK 5 = true := by decide +kernel
theorem tri6 : tripleOK 6 = true := by decide +kernel
theorem tri7 : tripleOK 7 = true := by decide +kernel
theorem tri8 : tripleOK 8 = true := by decide +kernel
theorem tri9 : tripleOK 9 = true := by decide +kernel
theorem tri10 : tripleOK 10 = true := by decide +kernel
theorem tri11 : tripleOK 11 = true := by decide +kernel
theorem tri12 : tripleOK 12 = true := by decide +kernel
theorem tri13 : tripleOK 13 = true := by decide +kernel
theorem tri14 : tripleOK 14 = true := by decide +kernel
theorem tri15 : tripleOK 15 = true := by decide +kernel
theorem tri16 : tripleOK 16 = true := by decide +kernel
theorem tri17 : tripleOK 17 = true := by decide +kernel
theorem ent0_ok : UConeData.ent0.all entryOK = true := by decide +kernel
theorem ent1_ok : UConeData.ent1.all entryOK = true := by decide +kernel
theorem ent2_ok : UConeData.ent2.all entryOK = true := by decide +kernel
theorem ent3_ok : UConeData.ent3.all entryOK = true := by decide +kernel
theorem ent4_ok : UConeData.ent4.all entryOK = true := by decide +kernel
theorem ent5_ok : UConeData.ent5.all entryOK = true := by decide +kernel
theorem ent6_ok : UConeData.ent6.all entryOK = true := by decide +kernel
theorem ent7_ok : UConeData.ent7.all entryOK = true := by decide +kernel
theorem ent8_ok : UConeData.ent8.all entryOK = true := by decide +kernel
theorem ent9_ok : UConeData.ent9.all entryOK = true := by decide +kernel
theorem ent10_ok : UConeData.ent10.all entryOK = true := by decide +kernel
theorem ent11_ok : UConeData.ent11.all entryOK = true := by decide +kernel
theorem ent12_ok : UConeData.ent12.all entryOK = true := by decide +kernel
theorem ent13_ok : UConeData.ent13.all entryOK = true := by decide +kernel
theorem ent14_ok : UConeData.ent14.all entryOK = true := by decide +kernel
theorem ent15_ok : UConeData.ent15.all entryOK = true := by decide +kernel
theorem ent16_ok : UConeData.ent16.all entryOK = true := by decide +kernel
theorem ent17_ok : UConeData.ent17.all entryOK = true := by decide +kernel
theorem ent18_ok : UConeData.ent18.all entryOK = true := by decide +kernel
theorem ent19_ok : UConeData.ent19.all entryOK = true := by decide +kernel
theorem ent20_ok : UConeData.ent20.all entryOK = true := by decide +kernel
theorem ent21_ok : UConeData.ent21.all entryOK = true := by decide +kernel
theorem ent22_ok : UConeData.ent22.all entryOK = true := by decide +kernel
theorem ent23_ok : UConeData.ent23.all entryOK = true := by decide +kernel
theorem ent24_ok : UConeData.ent24.all entryOK = true := by decide +kernel
theorem ent25_ok : UConeData.ent25.all entryOK = true := by decide +kernel
theorem ent26_ok : UConeData.ent26.all entryOK = true := by decide +kernel
theorem ent27_ok : UConeData.ent27.all entryOK = true := by decide +kernel
theorem ent28_ok : UConeData.ent28.all entryOK = true := by decide +kernel
theorem ent29_ok : UConeData.ent29.all entryOK = true := by decide +kernel
theorem ent30_ok : UConeData.ent30.all entryOK = true := by decide +kernel
theorem ent31_ok : UConeData.ent31.all entryOK = true := by decide +kernel
theorem ent32_ok : UConeData.ent32.all entryOK = true := by decide +kernel
theorem ent33_ok : UConeData.ent33.all entryOK = true := by decide +kernel
theorem ent34_ok : UConeData.ent34.all entryOK = true := by decide +kernel
theorem ent35_ok : UConeData.ent35.all entryOK = true := by decide +kernel
theorem ent36_ok : UConeData.ent36.all entryOK = true := by decide +kernel
theorem ent37_ok : UConeData.ent37.all entryOK = true := by decide +kernel
theorem ent38_ok : UConeData.ent38.all entryOK = true := by decide +kernel
theorem ent39_ok : UConeData.ent39.all entryOK = true := by decide +kernel
theorem ent40_ok : UConeData.ent40.all entryOK = true := by decide +kernel
theorem ent41_ok : UConeData.ent41.all entryOK = true := by decide +kernel
theorem ent42_ok : UConeData.ent42.all entryOK = true := by decide +kernel
theorem ent43_ok : UConeData.ent43.all entryOK = true := by decide +kernel
theorem ent44_ok : UConeData.ent44.all entryOK = true := by decide +kernel
theorem ent45_ok : UConeData.ent45.all entryOK = true := by decide +kernel
theorem ent46_ok : UConeData.ent46.all entryOK = true := by decide +kernel
theorem ent47_ok : UConeData.ent47.all entryOK = true := by decide +kernel
theorem ent48_ok : UConeData.ent48.all entryOK = true := by decide +kernel
theorem ent49_ok : UConeData.ent49.all entryOK = true := by decide +kernel
theorem ent50_ok : UConeData.ent50.all entryOK = true := by decide +kernel
theorem ent51_ok : UConeData.ent51.all entryOK = true := by decide +kernel
theorem ent52_ok : UConeData.ent52.all entryOK = true := by decide +kernel
theorem ent53_ok : UConeData.ent53.all entryOK = true := by decide +kernel
theorem ent54_ok : UConeData.ent54.all entryOK = true := by decide +kernel
theorem ent55_ok : UConeData.ent55.all entryOK = true := by decide +kernel
theorem ent56_ok : UConeData.ent56.all entryOK = true := by decide +kernel
theorem ent57_ok : UConeData.ent57.all entryOK = true := by decide +kernel
theorem ent58_ok : UConeData.ent58.all entryOK = true := by decide +kernel
theorem ent59_ok : UConeData.ent59.all entryOK = true := by decide +kernel
theorem ent60_ok : UConeData.ent60.all entryOK = true := by decide +kernel
theorem ent61_ok : UConeData.ent61.all entryOK = true := by decide +kernel
theorem ent62_ok : UConeData.ent62.all entryOK = true := by decide +kernel
theorem ent63_ok : UConeData.ent63.all entryOK = true := by decide +kernel
theorem ent64_ok : UConeData.ent64.all entryOK = true := by decide +kernel
theorem ent65_ok : UConeData.ent65.all entryOK = true := by decide +kernel
theorem ent66_ok : UConeData.ent66.all entryOK = true := by decide +kernel
theorem ent67_ok : UConeData.ent67.all entryOK = true := by decide +kernel
theorem ent68_ok : UConeData.ent68.all entryOK = true := by decide +kernel
theorem ent69_ok : UConeData.ent69.all entryOK = true := by decide +kernel
theorem ent70_ok : UConeData.ent70.all entryOK = true := by decide +kernel
theorem ent71_ok : UConeData.ent71.all entryOK = true := by decide +kernel
theorem ent72_ok : UConeData.ent72.all entryOK = true := by decide +kernel
theorem ent73_ok : UConeData.ent73.all entryOK = true := by decide +kernel
theorem ent74_ok : UConeData.ent74.all entryOK = true := by decide +kernel
theorem ent75_ok : UConeData.ent75.all entryOK = true := by decide +kernel
theorem ent76_ok : UConeData.ent76.all entryOK = true := by decide +kernel
theorem ent77_ok : UConeData.ent77.all entryOK = true := by decide +kernel
theorem ent78_ok : UConeData.ent78.all entryOK = true := by decide +kernel
theorem ent79_ok : UConeData.ent79.all entryOK = true := by decide +kernel
theorem ent80_ok : UConeData.ent80.all entryOK = true := by decide +kernel
theorem ent81_ok : UConeData.ent81.all entryOK = true := by decide +kernel
theorem ent82_ok : UConeData.ent82.all entryOK = true := by decide +kernel
theorem ent83_ok : UConeData.ent83.all entryOK = true := by decide +kernel
theorem ent84_ok : UConeData.ent84.all entryOK = true := by decide +kernel
theorem ent85_ok : UConeData.ent85.all entryOK = true := by decide +kernel
theorem ent86_ok : UConeData.ent86.all entryOK = true := by decide +kernel
theorem ent87_ok : UConeData.ent87.all entryOK = true := by decide +kernel
theorem ent88_ok : UConeData.ent88.all entryOK = true := by decide +kernel
theorem ent89_ok : UConeData.ent89.all entryOK = true := by decide +kernel
theorem ent90_ok : UConeData.ent90.all entryOK = true := by decide +kernel
theorem ent91_ok : UConeData.ent91.all entryOK = true := by decide +kernel
theorem ent92_ok : UConeData.ent92.all entryOK = true := by decide +kernel
theorem ent93_ok : UConeData.ent93.all entryOK = true := by decide +kernel
theorem ent94_ok : UConeData.ent94.all entryOK = true := by decide +kernel
theorem ent95_ok : UConeData.ent95.all entryOK = true := by decide +kernel
theorem ent96_ok : UConeData.ent96.all entryOK = true := by decide +kernel
theorem ent97_ok : UConeData.ent97.all entryOK = true := by decide +kernel
theorem ent98_ok : UConeData.ent98.all entryOK = true := by decide +kernel
theorem ent99_ok : UConeData.ent99.all entryOK = true := by decide +kernel
theorem ent100_ok : UConeData.ent100.all entryOK = true := by decide +kernel
theorem ent101_ok : UConeData.ent101.all entryOK = true := by decide +kernel
theorem ent102_ok : UConeData.ent102.all entryOK = true := by decide +kernel
theorem ent103_ok : UConeData.ent103.all entryOK = true := by decide +kernel
theorem ent104_ok : UConeData.ent104.all entryOK = true := by decide +kernel
theorem ent105_ok : UConeData.ent105.all entryOK = true := by decide +kernel
theorem ent106_ok : UConeData.ent106.all entryOK = true := by decide +kernel
theorem ent107_ok : UConeData.ent107.all entryOK = true := by decide +kernel
theorem ent108_ok : UConeData.ent108.all entryOK = true := by decide +kernel
theorem ent109_ok : UConeData.ent109.all entryOK = true := by decide +kernel
theorem ent110_ok : UConeData.ent110.all entryOK = true := by decide +kernel
theorem ent111_ok : UConeData.ent111.all entryOK = true := by decide +kernel
theorem ent112_ok : UConeData.ent112.all entryOK = true := by decide +kernel
theorem ent113_ok : UConeData.ent113.all entryOK = true := by decide +kernel
theorem ent114_ok : UConeData.ent114.all entryOK = true := by decide +kernel
theorem ent115_ok : UConeData.ent115.all entryOK = true := by decide +kernel
theorem ent116_ok : UConeData.ent116.all entryOK = true := by decide +kernel
theorem ent117_ok : UConeData.ent117.all entryOK = true := by decide +kernel
theorem ent118_ok : UConeData.ent118.all entryOK = true := by decide +kernel
theorem ent119_ok : UConeData.ent119.all entryOK = true := by decide +kernel
theorem ent120_ok : UConeData.ent120.all entryOK = true := by decide +kernel
theorem ent121_ok : UConeData.ent121.all entryOK = true := by decide +kernel
theorem ent122_ok : UConeData.ent122.all entryOK = true := by decide +kernel
theorem ent123_ok : UConeData.ent123.all entryOK = true := by decide +kernel
theorem ent124_ok : UConeData.ent124.all entryOK = true := by decide +kernel
theorem ent125_ok : UConeData.ent125.all entryOK = true := by decide +kernel
theorem ent126_ok : UConeData.ent126.all entryOK = true := by decide +kernel
theorem ent127_ok : UConeData.ent127.all entryOK = true := by decide +kernel
theorem ent128_ok : UConeData.ent128.all entryOK = true := by decide +kernel
theorem ent129_ok : UConeData.ent129.all entryOK = true := by decide +kernel
theorem ent130_ok : UConeData.ent130.all entryOK = true := by decide +kernel
theorem ent131_ok : UConeData.ent131.all entryOK = true := by decide +kernel
theorem ent132_ok : UConeData.ent132.all entryOK = true := by decide +kernel
theorem ent133_ok : UConeData.ent133.all entryOK = true := by decide +kernel
theorem ent134_ok : UConeData.ent134.all entryOK = true := by decide +kernel
theorem ent135_ok : UConeData.ent135.all entryOK = true := by decide +kernel
theorem ent136_ok : UConeData.ent136.all entryOK = true := by decide +kernel
theorem ent137_ok : UConeData.ent137.all entryOK = true := by decide +kernel
theorem ent138_ok : UConeData.ent138.all entryOK = true := by decide +kernel
theorem ent139_ok : UConeData.ent139.all entryOK = true := by decide +kernel
theorem ent140_ok : UConeData.ent140.all entryOK = true := by decide +kernel
theorem ent141_ok : UConeData.ent141.all entryOK = true := by decide +kernel
theorem ent142_ok : UConeData.ent142.all entryOK = true := by decide +kernel
theorem ent143_ok : UConeData.ent143.all entryOK = true := by decide +kernel
theorem ent144_ok : UConeData.ent144.all entryOK = true := by decide +kernel
theorem ent145_ok : UConeData.ent145.all entryOK = true := by decide +kernel
theorem ent146_ok : UConeData.ent146.all entryOK = true := by decide +kernel
theorem ent147_ok : UConeData.ent147.all entryOK = true := by decide +kernel
theorem ent148_ok : UConeData.ent148.all entryOK = true := by decide +kernel
theorem ent149_ok : UConeData.ent149.all entryOK = true := by decide +kernel
theorem ent150_ok : UConeData.ent150.all entryOK = true := by decide +kernel
theorem ent151_ok : UConeData.ent151.all entryOK = true := by decide +kernel
theorem ent152_ok : UConeData.ent152.all entryOK = true := by decide +kernel
theorem ent153_ok : UConeData.ent153.all entryOK = true := by decide +kernel
theorem ent154_ok : UConeData.ent154.all entryOK = true := by decide +kernel
theorem ent155_ok : UConeData.ent155.all entryOK = true := by decide +kernel
theorem ent156_ok : UConeData.ent156.all entryOK = true := by decide +kernel
theorem ent157_ok : UConeData.ent157.all entryOK = true := by decide +kernel
theorem ent158_ok : UConeData.ent158.all entryOK = true := by decide +kernel
theorem ent159_ok : UConeData.ent159.all entryOK = true := by decide +kernel
theorem ent160_ok : UConeData.ent160.all entryOK = true := by decide +kernel
theorem ent161_ok : UConeData.ent161.all entryOK = true := by decide +kernel
theorem ent162_ok : UConeData.ent162.all entryOK = true := by decide +kernel
theorem ent163_ok : UConeData.ent163.all entryOK = true := by decide +kernel
theorem ent164_ok : UConeData.ent164.all entryOK = true := by decide +kernel
theorem ent165_ok : UConeData.ent165.all entryOK = true := by decide +kernel
theorem ent166_ok : UConeData.ent166.all entryOK = true := by decide +kernel
theorem ent167_ok : UConeData.ent167.all entryOK = true := by decide +kernel
theorem ent168_ok : UConeData.ent168.all entryOK = true := by decide +kernel
theorem ent169_ok : UConeData.ent169.all entryOK = true := by decide +kernel
theorem ent170_ok : UConeData.ent170.all entryOK = true := by decide +kernel
theorem ent171_ok : UConeData.ent171.all entryOK = true := by decide +kernel
theorem ent172_ok : UConeData.ent172.all entryOK = true := by decide +kernel
theorem ent173_ok : UConeData.ent173.all entryOK = true := by decide +kernel
theorem ent174_ok : UConeData.ent174.all entryOK = true := by decide +kernel
theorem ent175_ok : UConeData.ent175.all entryOK = true := by decide +kernel
theorem ent176_ok : UConeData.ent176.all entryOK = true := by decide +kernel
theorem ent177_ok : UConeData.ent177.all entryOK = true := by decide +kernel
theorem ent178_ok : UConeData.ent178.all entryOK = true := by decide +kernel
theorem ent179_ok : UConeData.ent179.all entryOK = true := by decide +kernel
theorem ent180_ok : UConeData.ent180.all entryOK = true := by decide +kernel
theorem ent181_ok : UConeData.ent181.all entryOK = true := by decide +kernel
theorem ent182_ok : UConeData.ent182.all entryOK = true := by decide +kernel
theorem mirC0 : UConeData.mir0.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC1 : UConeData.mir1.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC2 : UConeData.mir2.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC3 : UConeData.mir3.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC4 : UConeData.mir4.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC5 : UConeData.mir5.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC6 : UConeData.mir6.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC7 : UConeData.mir7.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC8 : UConeData.mir8.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC9 : UConeData.mir9.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC10 : UConeData.mir10.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC11 : UConeData.mir11.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC12 : UConeData.mir12.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC13 : UConeData.mir13.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC14 : UConeData.mir14.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC15 : UConeData.mir15.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC16 : UConeData.mir16.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC17 : UConeData.mir17.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC18 : UConeData.mir18.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC19 : UConeData.mir19.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem covC0 : (List.range' 0 100).all covP = true := by decide +kernel
theorem covC1 : (List.range' 100 100).all covP = true := by decide +kernel
theorem covC2 : (List.range' 200 100).all covP = true := by decide +kernel
theorem covC3 : (List.range' 300 100).all covP = true := by decide +kernel
theorem covC4 : (List.range' 400 100).all covP = true := by decide +kernel
theorem covC5 : (List.range' 500 100).all covP = true := by decide +kernel
theorem covC6 : (List.range' 600 100).all covP = true := by decide +kernel
theorem covC7 : (List.range' 700 100).all covP = true := by decide +kernel
theorem covC8 : (List.range' 800 100).all covP = true := by decide +kernel
theorem covC9 : (List.range' 900 100).all covP = true := by decide +kernel
theorem covC10 : (List.range' 1000 100).all covP = true := by decide +kernel
theorem covC11 : (List.range' 1100 100).all covP = true := by decide +kernel
theorem covC12 : (List.range' 1200 100).all covP = true := by decide +kernel
theorem covC13 : (List.range' 1300 100).all covP = true := by decide +kernel
theorem covC14 : (List.range' 1400 100).all covP = true := by decide +kernel
theorem covC15 : (List.range' 1500 100).all covP = true := by decide +kernel
theorem covC16 : (List.range' 1600 100).all covP = true := by decide +kernel
theorem covC17 : (List.range' 1700 16).all covP = true := by decide +kernel

end EL.UCone
