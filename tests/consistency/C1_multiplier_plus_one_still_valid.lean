import EnzymeLoadingLean.S88UPart
namespace EL.S88
set_option maxRecDepth 200000
-- every multiplier numerator + 1: still a valid certificate (slack); Python check_mult also accepts it
def bad : Cert := { cert false 0 with mult := (cert false 0).mult.map (fun (j, m, e) => (j, m + 1, e)) }
#eval bad.check  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad.check = true := by decide +kernel
end EL.S88
