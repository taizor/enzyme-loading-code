/-
  Phase 43: **the safe side for letters at actual positions** (Lemma S55 with `safe_transfer`).

  `safe_positions`: a closed path of T ≥ 3 tiers, integer sizes ≥ 1, W ≥ W*: take on every tier any local monomial at any
  realizable positions of the tier (the real letter `LetterAt.realMat` built from the column templates, no stored letter
  in the statement).  The (1, 19) entry of the product of the 20-state matrices is ≥ 0.  `safe_positions2`: T = 2.
-/
import EnzymeLoadingLean.SafeTransfer
import EnzymeLoadingLean.GenRed2

set_option Elab.async false

namespace EL.Safe
open EL EL.S58 EL.Path EL.Words EL.Cone EL.Deriv EL.GenRed

/-- products of cone members, tier by tier -/
theorem prodFrom_cone (S : ℕ → Set S58.Mat) (f : ℕ → S58.Mat) : ∀ k, (∀ c < k, InCone (S c) (f c)) →
    InCone {G | ∃ g : ℕ → S58.Mat, (∀ c < k, g c ∈ S c) ∧ G = prodFrom g 0 k} (prodFrom f 0 k)
  | 0, _ => inCone_of_mem _ _ ⟨fun _ => 1, by simp, rfl⟩
  | k + 1, h => by
    have ih := prodFrom_cone S f k (fun c hc => h c (by omega))
    have h1 := h k (by omega)
    simp only [prodFrom, zero_add]
    refine inCone_mono _ _ ?_ _ (inCone_mul _ _ _ _ ih h1)
    rintro G ⟨A, ⟨g, hg, rfl⟩, B, hB, rfl⟩
    refine ⟨fun c => if c = k then B else g c, fun c hc => ?_, ?_⟩
    · by_cases hck : c = k
      · simp only [hck, ite_true]; exact hB
      · simp only [hck, ite_false]; exact hg c (by omega)
    · simp only [prodFrom, zero_add, ite_true]
      congr 1
      exact prodFrom_congr _ _ 0 0 k (fun u hu => by simp [show u ≠ k by omega])

theorem gens_lt : ∀ t < 3, (gensOf t).all (fun g => decide (g < EL.LGen.cntOf t)) = true := by decide +kernel

/-- a statement on all words gives the statement on all products of letters at actual positions -/
theorem positions_of_words (T : ℕ) (hT : 2 ≤ T) (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ)
    (h : ∀ w, Valid true T w → 0 ≤ val true T N W w) (q : ℕ → EL.TierLink.LetterAt)
    (hq : ∀ c < T, LetterOK W (tierType true T c) (N c) (q c)) :
    0 ≤ prodFrom (fun c => (q c).realMat W) 0 T 1 19 := by
  refine entry_nonneg_of_inCone _ _ (prodFrom_cone (fun c => GS (tierType true T c) (N c : ℝ) W) _ T
    (fun c hc => LetterOK.cone W _ _ (tierType_lt true T c) (hN c) _ (hq c hc))) _ _ ?_
  rintro G ⟨g, hg, rfl⟩
  have hg' : ∀ c, ∃ i, c < T → i ∈ gensOf (tierType true T c) ∧ g c = mat (letterOf (tierType true T c) i) (N c : ℝ) W := by
    intro c
    by_cases hc : c < T
    · obtain ⟨i, hi, he⟩ := hg c hc; exact ⟨i, fun _ => ⟨hi, he⟩⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose w hw using hg'
  have hv : Valid true T w := ⟨by omega, fun _ => hT, fun c hc => by
    have := List.all_eq_true.1 (gens_lt _ (tierType_lt true T c)) _ (hw c hc).1
    simpa using this⟩
  have e : prodFrom g 0 T = prodFrom (tierMat true T N W w) 0 T :=
    prodFrom_congr _ _ 0 0 T (fun u hu => by rw [zero_add, (hw u hu).2]; rfl)
  rw [e]
  exact h w hv

section
variable (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ)
include hN

/-- **the safe side at actual positions, T ≥ 3** -/
theorem safe_positions (T : ℕ) (hT : 3 ≤ T) (hW : WstarT (fun u => (N u : ℝ)) T ≤ W) (q : ℕ → EL.TierLink.LetterAt)
    (hq : ∀ c < T, LetterOK W (tierType true T c) (N c) (q c)) : 0 ≤ prodFrom (fun c => (q c).realMat W) 0 T 1 19 :=
  positions_of_words T (by omega) N hN W (fun w hv => safe_transfer N hN W T hT hW w hv) q hq

/-- **the safe side at actual positions, T = 2** -/
theorem safe_positions2 (hW : 3 * (N 0 : ℝ) * (N 1 + 1) + 2 * N 1 - 1 ≤ W) (q : ℕ → EL.TierLink.LetterAt)
    (hq : ∀ c < 2, LetterOK W (tierType true 2 c) (N c) (q c)) : 0 ≤ prodFrom (fun c => (q c).realMat W) 0 2 1 19 :=
  positions_of_words 2 le_rfl N hN W (fun w hv => safe_transfer2 N hN W hW w hv) q hq
end

end EL.Safe
