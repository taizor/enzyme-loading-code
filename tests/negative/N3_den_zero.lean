import EnzymeLoadingLean.S88UPart
namespace EL.S88
set_option maxRecDepth 200000
-- common denominator 0
def bad : Cert := { cert false 0 with den := 0 }
#eval bad.check  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad.check = true := by decide +kernel
end EL.S88
