-- Refutation (Phase 06): the sign gauge cannot be omitted on prefixes: at the state (0,1,1; 1,1,0) (D = -1) the entries
-- of the two conventions differ (TRANSFER_SIGN_GAUGE (c)); only full words agree.
import EnzymeLoadingLean.Transfer20
open EL.Transfer
theorem refute : ¬ ∀ M : Mat, conj M initial 12 = M initial 12 := by
  intro h
  have h1 := h (Matrix.of fun _ _ => (1 : ℝ))
  have h2 := conj_apply (Matrix.of fun _ _ => (1 : ℝ)) initial 12
  have e : gauge initial * gauge 12 = -1 := by decide
  have e' : ((gauge initial : ℝ) * (gauge 12 : ℝ)) = -1 := by exact_mod_cast e
  rw [h1, e'] at h2; simp at h2; linarith
