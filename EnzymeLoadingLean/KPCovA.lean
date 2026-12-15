/- Phase 09 (B6): the K row test for the K classes 0..399 (20 per theorem: 100 per theorem ran out of memory). -/
import EnzymeLoadingLean.KPCov
namespace EL.KPCov
theorem kcls_0 : (List.range' 0 20).all kclsOK = true := by decide +kernel
theorem kcls_1 : (List.range' 20 20).all kclsOK = true := by decide +kernel
theorem kcls_2 : (List.range' 40 20).all kclsOK = true := by decide +kernel
theorem kcls_3 : (List.range' 60 20).all kclsOK = true := by decide +kernel
theorem kcls_4 : (List.range' 80 20).all kclsOK = true := by decide +kernel
theorem kcls_5 : (List.range' 100 20).all kclsOK = true := by decide +kernel
theorem kcls_6 : (List.range' 120 20).all kclsOK = true := by decide +kernel
theorem kcls_7 : (List.range' 140 20).all kclsOK = true := by decide +kernel
theorem kcls_8 : (List.range' 160 20).all kclsOK = true := by decide +kernel
theorem kcls_9 : (List.range' 180 20).all kclsOK = true := by decide +kernel
theorem kcls_10 : (List.range' 200 20).all kclsOK = true := by decide +kernel
theorem kcls_11 : (List.range' 220 20).all kclsOK = true := by decide +kernel
theorem kcls_12 : (List.range' 240 20).all kclsOK = true := by decide +kernel
theorem kcls_13 : (List.range' 260 20).all kclsOK = true := by decide +kernel
theorem kcls_14 : (List.range' 280 20).all kclsOK = true := by decide +kernel
theorem kcls_15 : (List.range' 300 20).all kclsOK = true := by decide +kernel
theorem kcls_16 : (List.range' 320 20).all kclsOK = true := by decide +kernel
theorem kcls_17 : (List.range' 340 20).all kclsOK = true := by decide +kernel
theorem kcls_18 : (List.range' 360 20).all kclsOK = true := by decide +kernel
theorem kcls_19 : (List.range' 380 20).all kclsOK = true := by decide +kernel
end EL.KPCov
