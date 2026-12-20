/-
  Phase 16: the hypotheses (H0), (H1) of Proposition S58 for the threshold W* = EL.Path.WstarT, as far as they are
  proved: (H0) on paths of at least 4 tiers (EL.Cone.generator_domain), (H1) for sub-paths of at least 3 tiers
  (Proposition S59, EL.H1.S59_sub).  Sub-paths of 1 or 2 tiers (which the reduction meets at cuts next to an end) and
  paths of at most 3 tiers have their own thresholds in the supplement (S150) and are not covered here.
-/
import EnzymeLoadingLean.S58
import EnzymeLoadingLean.H1S59

namespace EL.S58
open EL.Path

/-- (H0) for W*, T ≥ 4 -/
theorem H0_WstarT (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (T : ℕ) (hT : 4 ≤ T) :
    ∀ u < T, 2 * (N u : ℝ) - 1 ≤ WstarT (fun u => (N u : ℝ)) T := by
  intro u hu
  obtain ⟨m, rfl⟩ : ∃ m, T = m + 4 := ⟨T - 4, by omega⟩
  exact EL.Cone.generator_domain _ (fun u => by exact_mod_cast hN u) m _ le_rfl u (by omega)

/-- (H1) for W*, sub-paths of at least 3 tiers -/
theorem H1_WstarT (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (a T' T : ℕ) (h3 : 3 ≤ T') (hle : a + T' ≤ T) :
    WstarT (fun u => (N (u + a) : ℝ)) T' ≤ WstarT (fun u => (N u : ℝ)) T := by
  have := EL.H1.S59_sub (fun u => (N u : ℝ)) (fun u => by exact_mod_cast hN u) a T' T h3 hle
  beta_reduce at this
  exact this

end EL.S58
