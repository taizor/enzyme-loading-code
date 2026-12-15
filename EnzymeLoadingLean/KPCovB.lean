/- Phase 09 (B6): the K row test for the K classes 400..799 (20 per theorem: 100 per theorem ran out of memory). -/
import EnzymeLoadingLean.KPCov
namespace EL.KPCov
theorem kcls_20 : (List.range' 400 20).all kclsOK = true := by decide +kernel
theorem kcls_21 : (List.range' 420 20).all kclsOK = true := by decide +kernel
theorem kcls_22 : (List.range' 440 20).all kclsOK = true := by decide +kernel
theorem kcls_23 : (List.range' 460 20).all kclsOK = true := by decide +kernel
theorem kcls_24 : (List.range' 480 20).all kclsOK = true := by decide +kernel
theorem kcls_25 : (List.range' 500 20).all kclsOK = true := by decide +kernel
theorem kcls_26 : (List.range' 520 20).all kclsOK = true := by decide +kernel
theorem kcls_27 : (List.range' 540 20).all kclsOK = true := by decide +kernel
theorem kcls_28 : (List.range' 560 20).all kclsOK = true := by decide +kernel
theorem kcls_29 : (List.range' 580 20).all kclsOK = true := by decide +kernel
theorem kcls_30 : (List.range' 600 20).all kclsOK = true := by decide +kernel
theorem kcls_31 : (List.range' 620 20).all kclsOK = true := by decide +kernel
theorem kcls_32 : (List.range' 640 20).all kclsOK = true := by decide +kernel
theorem kcls_33 : (List.range' 660 20).all kclsOK = true := by decide +kernel
theorem kcls_34 : (List.range' 680 20).all kclsOK = true := by decide +kernel
theorem kcls_35 : (List.range' 700 20).all kclsOK = true := by decide +kernel
theorem kcls_36 : (List.range' 720 20).all kclsOK = true := by decide +kernel
theorem kcls_37 : (List.range' 740 20).all kclsOK = true := by decide +kernel
theorem kcls_38 : (List.range' 760 20).all kclsOK = true := by decide +kernel
theorem kcls_39 : (List.range' 780 20).all kclsOK = true := by decide +kernel
end EL.KPCov
