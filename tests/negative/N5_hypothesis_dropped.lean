import EnzymeLoadingLean.S88UPart
namespace EL.S88
set_option maxRecDepth 200000
-- the base inequality G_4 (z - b_{L-2}) removed: indices shift, its multiplier no longer applies
def bad : Cert := { cert false 0 with base := (cert false 0).base.eraseIdx 4 }
#eval bad.check  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad.check = true := by decide +kernel
end EL.S88
