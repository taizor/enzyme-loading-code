-- generated: kernel proofs that the stored s_f expansions of block 1 are right
import EnzymeLoadingLean.Batch.Sf1

namespace EL.S88.Batch
open EL EL.S88

set_option maxRecDepth 200000

theorem sfF_U001 : sfExp cacheF U001.d = U001.sfF := by decide +kernel
theorem sfT_U001 : sfExp cacheT U001.d = U001.sfT := by decide +kernel

end EL.S88.Batch
