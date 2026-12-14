import EnzymeLoadingLean.Batch.Check1
namespace EL.S88.Batch
open EL EL.S88
set_option maxRecDepth 200000
-- a multiplier monomial with a trailing zero exponent (not canonical)
def bad : Bool := Cert.checkStrict 7 { certOf U001 0 with mult := (certOf U001 0).mult.map (fun (j, m, e) => (j, m, e ++ [0])) }
#eval bad  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad = true := by decide +kernel
end EL.S88.Batch
