-- generated: kernel proofs that the stored s_f expansions of block 2 are right
import EnzymeLoadingLean.Batch.Sf2

namespace EL.S88.Batch
open EL EL.S88

set_option maxRecDepth 200000

theorem sfF_U002 : sfExp cacheF U002.d = U002.sfF := by decide +kernel
theorem sfT_U002 : sfExp cacheT U002.d = U002.sfT := by decide +kernel
theorem sfF_U003 : sfExp cacheF U003.d = U003.sfF := by decide +kernel
theorem sfT_U003 : sfExp cacheT U003.d = U003.sfT := by decide +kernel
theorem sfF_U004 : sfExp cacheF U004.d = U004.sfF := by decide +kernel
theorem sfT_U004 : sfExp cacheT U004.d = U004.sfT := by decide +kernel
theorem sfF_U005 : sfExp cacheF U005.d = U005.sfF := by decide +kernel
theorem sfT_U005 : sfExp cacheT U005.d = U005.sfT := by decide +kernel

end EL.S88.Batch
