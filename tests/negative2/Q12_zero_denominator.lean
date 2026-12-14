import EnzymeLoadingLean.Batch.Check1
namespace EL.S88.Batch
open EL EL.S88
set_option maxRecDepth 200000
-- denominator 0
def bad : Bool := Cert.checkStrict 7 { certOf U001 1 with den := 0 }
#eval bad  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad = true := by decide +kernel
end EL.S88.Batch
