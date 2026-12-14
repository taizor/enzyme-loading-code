import EnzymeLoadingLean.Batch.Check1
namespace EL.S88.Batch
open EL EL.S88
set_option maxRecDepth 200000
-- a stored s_f expansion with an extra term
def bad : Bool := decide (sfExp cacheF U001.d = (1, [1]) :: U001.sfF)
#eval bad  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad = true := by decide +kernel
end EL.S88.Batch
