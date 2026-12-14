import EnzymeLoadingLean.Batch.Check1
namespace EL.S88.Batch
open EL EL.S88
set_option maxRecDepth 200000
-- a multiplier monomial over 8 variables (only 7 exist)
def bad : Bool := Cert.checkStrict 7 { certOf U001 1 with mult := [(0, 0, [0,0,0,0,0,0,0,1])] }
#eval bad  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad = true := by decide +kernel
end EL.S88.Batch
