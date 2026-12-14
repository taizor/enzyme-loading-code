import EnzymeLoadingLean.S88UPart
namespace EL.S88
set_option maxRecDepth 200000
-- every multiplier multiplied by 10^6 (far too much subtracted; Python check_mult also rejects)
def bad : Cert := { cert false 0 with mult := (cert false 0).mult.map (fun (j, m, e) => (j, m * 1000000, e)) }
#eval bad.check  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad.check = true := by decide +kernel
end EL.S88
