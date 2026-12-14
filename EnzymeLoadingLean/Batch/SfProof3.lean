-- generated: kernel proofs that the stored s_f expansions of block 3 are right
import EnzymeLoadingLean.Batch.Sf3

namespace EL.S88.Batch
open EL EL.S88

set_option maxRecDepth 200000

theorem sfF_U006 : sfExp cacheF U006.d = U006.sfF := by decide +kernel
theorem sfT_U006 : sfExp cacheT U006.d = U006.sfT := by decide +kernel
theorem sfF_U007 : sfExp cacheF U007.d = U007.sfF := by decide +kernel
theorem sfT_U007 : sfExp cacheT U007.d = U007.sfT := by decide +kernel
theorem sfF_U008 : sfExp cacheF U008.d = U008.sfF := by decide +kernel
theorem sfT_U008 : sfExp cacheT U008.d = U008.sfT := by decide +kernel
theorem sfF_U009 : sfExp cacheF U009.d = U009.sfF := by decide +kernel
theorem sfT_U009 : sfExp cacheT U009.d = U009.sfT := by decide +kernel
theorem sfF_U010 : sfExp cacheF U010.d = U010.sfF := by decide +kernel
theorem sfT_U010 : sfExp cacheT U010.d = U010.sfT := by decide +kernel

end EL.S88.Batch
