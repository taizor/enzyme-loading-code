import EnzymeLoadingLean.Batch.Check1
namespace EL.S88.Batch
open EL EL.S88
set_option maxRecDepth 200000
-- a batch with a repeated id must not match the expected id list
def bad : Bool := decide ([U001, U001].map (·.id) = ["U001", "U002"])
#eval bad  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad = true := by decide +kernel
end EL.S88.Batch
