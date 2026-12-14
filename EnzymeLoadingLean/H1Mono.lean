/-
  Phase 05 (H): the general lemma for H1 — monotonicity of the largest root of the threshold forms.
  If β ≤ β', δ' - δ ≤ 2 (β' - β), δ' ≤ β' and the largest root z* of the first form is ≥ 1, then W* ≤ W*'.
  (Q'(z*) = -Δβ (z* + 1) + Δδ ≤ 0, so z* is not beyond the largest root of Q'.)
-/
import EnzymeLoadingLean.Path

namespace EL.Path

theorem zstar_root (β δ : ℝ) (hd : δ ≤ β) (hβ : 0 ≤ β) :
    zstar β δ ^ 2 - β * zstar β δ - (β - δ) = 0 := by
  unfold zstar
  have hD : 0 ≤ β ^ 2 + 4 * β - 4 * δ := by nlinarith
  have hs := Real.sq_sqrt hD
  nlinarith [hs]

/-- **largest-root monotonicity** (H1): Δβ ≥ 0 and 2 Δβ - Δδ ≥ 0 give W*(β, δ) ≤ W*(β', δ') -/
theorem Wstar_mono (β δ β' δ' : ℝ) (hd : δ ≤ β) (hβ : 0 ≤ β) (hd' : δ' ≤ β') (hΔ : β ≤ β')
    (h2 : δ' - δ ≤ 2 * (β' - β)) (hz : 1 ≤ zstar β δ) : Wstar β δ ≤ Wstar β' δ' := by
  unfold Wstar
  have hr := zstar_root β δ hd hβ
  set z := zstar β δ
  have hD' : 0 ≤ β' ^ 2 + 4 * β' - 4 * δ' := by nlinarith
  have hs' := Real.sq_sqrt hD'
  have hs0 := Real.sqrt_nonneg (β' ^ 2 + 4 * β' - 4 * δ')
  set s := Real.sqrt (β' ^ 2 + 4 * β' - 4 * δ')
  -- Q'(z) ≤ 0
  have hq : z ^ 2 - β' * z - (β' - δ') ≤ 0 := by nlinarith
  by_contra hlt
  push Not at hlt
  have hgt : (β' + s) / 2 < z := by unfold zstar at hlt; linarith
  have h1 : s < 2 * z - β' := by linarith
  have h2' : s ^ 2 < (2 * z - β') ^ 2 := by nlinarith
  nlinarith

end EL.Path
