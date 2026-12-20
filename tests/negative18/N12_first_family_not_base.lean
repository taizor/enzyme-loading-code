-- Fail-closed (Phase 18): the base of the cone reduction lies outside the first family; the first-family class 196
-- (mode 4) is not a base class.
import EnzymeLoadingLean.UConeData
example : EL.UConeData.baseIds.contains 196 = true := by decide
