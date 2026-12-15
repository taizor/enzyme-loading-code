-- Positive (Phase 08): the main glue statements exist with the expected types (no sorry; axioms in AxiomAudit8).
import EnzymeLoadingLean
open EL EL.LGen EL.TailCov
#check @S55_local
#check @S55_translate
#check @S55_word
#check @rLetter_last_shift
#check @monomials_complete
#check @law_five_zero
#check @tail_zero_iff
#check @tail_eq_iff
#check @U_eq_iff
example : (List.range 3792).length = 3792 := List.length_range
