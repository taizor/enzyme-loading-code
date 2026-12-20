-- Positive (Phase 16, simplified in Phase 17): Lemma S57, every middle letter's column into the final state is zero or
-- equals the column of a last letter, for all n and W.
import EnzymeLoadingLean.S57
open EL.Deriv EL.Cone
example (g : ℕ) (n W : ℝ) :
    (∀ x, ev (letterOf 1 g) n W x 19 = 0) ∨
      ∃ j < 271, ∀ x, ev (letterOf 1 g) n W x 19 = ev (letterOf 2 j) n W x 19 :=
  EL.S57.S57_col g n W
