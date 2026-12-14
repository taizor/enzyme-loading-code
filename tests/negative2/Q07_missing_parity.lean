import EnzymeLoadingLean.Batch.Check1
namespace EL.S88.Batch
open EL EL.S88
set_option maxRecDepth 200000
-- an entry with the 8 certificates of one parity only
def bad : Bool := entryOK { U001 with ms := U001.ms.take 8 }
#eval bad  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad = true := by decide +kernel
end EL.S88.Batch
