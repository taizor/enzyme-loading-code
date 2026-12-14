/-
  Phase 02: the shared expansions for each parity, proved equal by the kernel to the expansions of the hand
  transcription (S88Forms), and the facts on X2, Z2, P2 used by the crude family.  The literals in S88CacheData
  were produced by compiled evaluation (gen/GenCache.lean); they are trusted only through these theorems.
-/
import EnzymeLoadingLean.S88CacheData

namespace EL.S88

set_option maxRecDepth 200000

theorem cacheF_ok : cacheF.ok false := by unfold Cache.ok; decide +kernel
theorem cacheT_ok : cacheT.ok true := by unfold Cache.ok; decide +kernel
theorem cacheF_aux : cacheF.auxOK = true := by decide +kernel
theorem cacheT_aux : cacheT.auxOK = true := by decide +kernel

end EL.S88
