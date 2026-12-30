/- The first guess for rings of even length (all enzymes change sign, S = ∅) is wrong: sizes 1, 1, 1, 3. -/
import EnzymeLoadingLean.Graph
open Finset EL.Gen

def sz (t : ℕ) : ℕ := if t = 3 then 3 else 1

/-- the product with S = ∅ is > 1 at 3.27, so its root is smaller; with S = {1, 2} it is still < 1 there, so a larger root exists -/
theorem refute : ¬ ∀ ω ∈ ringRoots 4 sz, ω ≤ 3.27 := by
  intro h
  obtain ⟨ω, a, b⟩ := root_after (univ : Finset (Fin 4)) (fun t => (sz t : ℝ)) (fun t _ => by fin_cases t <;> norm_num [sz]) (fun t => t = 1 ∨ t = 2) 3.27 (by norm_num)
    (by simp [Fin.prod_univ_four, rho, sz]; norm_num)
  refine absurd (h ω ⟨{1, 2}, by decide, by decide, fun t ht => ?_, ?_⟩) (not_le.2 a)
  · have : (sz t : ℝ) ≤ 3 := by fin_cases t <;> norm_num [sz]
    linarith
  · rw [show (univ \ {1, 2} : Finset (Fin 4)) = {0, 3} by decide, prod_pair (by decide), prod_pair (by decide)]
    refine Eq.trans ?_ b
    simp [Fin.prod_univ_four, rho, sz]; ring

example : (∏ t : Fin 4, rho (sz t) 3.27 False) > 1 := by simp [Fin.prod_univ_four, rho, sz]; norm_num
