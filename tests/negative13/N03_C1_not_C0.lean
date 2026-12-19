-- Fail-closed (Phase 13): a C1 letter (entry of K) is not among the K/P carriers of the dead words.
import EnzymeLoadingLean.FFDead
open EL EL.FF
example : isC0 ⟨9, by norm_num⟩ = true := by decide
