import EnzymeLoadingLean.Batch.Check1
namespace EL.S88.Batch
open EL EL.S88
set_option maxRecDepth 200000
-- the cache with one term of X2 changed: Cache.ok must fail
def badCache : Cache := { cacheF with X2 := (1, []) :: cacheF.X2 }
def bad : Bool := decide ((L2 false).1.toPoly = badCache.X2)
#eval bad  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad = true := by decide +kernel
end EL.S88.Batch
