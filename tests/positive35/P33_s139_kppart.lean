-- Positive (Phase 35): the special last generator 175 satisfies KPPART (q_k ≥ |q_l1| + |q_l2|).
import EnzymeLoadingLean.S139Class
open EL.S139
theorem positive : kpPartOK 175 = true := by decide +kernel
