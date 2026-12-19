-- Positive (Phase 14): Theorem S88 for the class of connected words rising once at L − 1, letters at actual
-- positions, without hypotheses (type of S88_class).
import EnzymeLoadingLean.S88Paper
open EL EL.S88Paper EL.GenRed
example (T : ℕ) (hT : 4 ≤ T) (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (W : ℝ)
    (hW : EL.Path.WstarT (fun t => (N t : ℝ)) T ≤ W) (qF qR qE : EL.TierLink.LetterAt) (qs : ℕ → EL.TierLink.LetterAt)
    (hF : LetterOK W 0 (N 0) qF) (hA : ∀ k < T - 3, LetterOK W 1 (N (k + 1)) (qs k))
    (hR : LetterOK W 1 (N (T - 2)) qR) (hE : LetterOK W 2 (N (T - 1)) qE) :
    0 ≤ classValM (qF.realMat W) ((List.range (T - 3)).map (fun k => (qs k).realMat W)) (qR.realMat W)
      (qE.realMat W) := S88_class T hT N hN W hW qF qR qE qs hF hA hR hE
