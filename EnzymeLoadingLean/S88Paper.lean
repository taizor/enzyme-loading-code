/-
  Phase 14: Theorem S88 of the supplement (Section S3.5) in its own terms, without hypotheses.

  Paper: "Let T ≥ 4 and W ≥ W*. Each of the 4,752 tails, made of a two-variable letter on tier L − 1 and a last
  generator on tier L, has a nonnegative value against every word made of single-variable letters on tiers
  0, …, L − 2."  Here T = m + 4 is the number of tiers (L = T − 1), the sizes N_t ≥ 1 are the numbers of sites,
  W* = `EL.Path.WstarT` (Theorem 25), the tails are the 144 × 33 products of the rise generators (`riseL`) and the
  last generators (`lastL`), the words are the stored 20-state letters of Lemma S55 (79 first, 728 middle letters,
  TIER_LETTER_DATABASE.json of v2.31), and the value against a word is the (initial, final) entry of the 20-state
  product on the class that stays on level 1 up to tier L − 2 (`EL.S82.classVal`).

  * `S88`: the statement for stored letters (T ≥ 4, every word, every tail).
  * `S88_class`: the class of connected words that rise once at L − 1, with letters at actual positions (realizable
    hull positions, Lemma S55 cones on every tier, Lemma S66 on the last tier), on every path with T ≥ 4: the value is
    ≥ 0.  This is the form in which Theorem S88 is used by Theorem S151.
  * `single_var_level`: the single-variable letters keep level 1 (so the restriction in `classVal` is exact on the
    words of the statement).
  Both hold without remaining hypotheses: (hU) is `EL.UConeBase.hU_cone_nat` (cone reduction, Phase 18), (hFF) is `EL.FF.hFF_proved`.
-/
import EnzymeLoadingLean.FFAll
import EnzymeLoadingLean.GenRed2

namespace EL.S88Paper
open EL EL.S88 EL.Deriv EL.Cone EL.PrefixKP EL.Tails EL.TailCov EL.S82 EL.Path EL.S88Asm EL.GenRed

/-- **Theorem S88** (stored letters) -/
theorem S88 (T : ℕ) (hT : 4 ≤ T) (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (W : ℝ)
    (hW : WstarT (fun t => (N t : ℝ)) T ≤ W) (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent)
    (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = T - 3) :
    ∀ r < 144, ∀ e < 33, 0 ≤ classVal (fun t => (N t : ℝ)) W F ws (riseL.getD r 0) (lastL.getD e 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, T = m + 4 := ⟨T - 4, by omega⟩
  exact EL.FF.S88_full N hN m W hW F hF ws hws (by omega)

/-- **Theorem S88** (the class: connected words rising once at L − 1, letters at actual positions) -/
theorem S88_class (T : ℕ) (hT : 4 ≤ T) (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (W : ℝ)
    (hW : WstarT (fun t => (N t : ℝ)) T ≤ W)
    (qF qR qE : EL.TierLink.LetterAt) (qs : ℕ → EL.TierLink.LetterAt)
    (hF : LetterOK W 0 (N 0) qF) (hA : ∀ k < T - 3, LetterOK W 1 (N (k + 1)) (qs k))
    (hR : LetterOK W 1 (N (T - 2)) qR) (hE : LetterOK W 2 (N (T - 1)) qE) :
    0 ≤ classValM (qF.realMat W) ((List.range (T - 3)).map (fun k => (qs k).realMat W)) (qR.realMat W)
      (qE.realMat W) := by
  obtain ⟨m, rfl⟩ : ∃ m, T = m + 4 := ⟨T - 4, by omega⟩
  have hn : ∀ t, 1 ≤ (fun t => (N t : ℝ)) t := fun t => by show (1 : ℝ) ≤ (N t : ℝ); exact_mod_cast hN t
  have e1 : m + 4 - 3 = m + 1 := by omega
  have e2 : m + 4 - 2 = m + 2 := by omega
  have e3 : m + 4 - 1 = m + 3 := by omega
  rw [e1] at hA ⊢; rw [e2] at hR; rw [e3] at hE
  exact S88_letterAt N hN m W hW (EL.UConeBase.hU_cone_nat N hN m W hW)
    (fun F hF ws hws hlen => EL.FF.hFF_proved _ hn m W hW F hF ws hws hlen) qF qR qE qs hF hA hR hE

set_option maxRecDepth 20000 in
/-- **the words of the class stay on level 1** (data, kernel): every middle letter with a level-1 block (the 28
single-variable letters of `EL.PrefixKP.midHint`) has no entry from level 1 out of level 1, and every other middle
letter has no entry between level-1 states; so on words of single-variable letters the restriction of `classVal` to
paths on level 1 is the full (initial, final) entry of the product. -/
theorem single_var_level : (List.range 728).all (fun i => match midHint.lookup i with
    | some _ => (TierDB.midL.getD i []).all (fun e => !(lev1 e.1) || lev1 e.2.1)
    | none => lev11Zero (TierDB.midL.getD i [])) = true := by decide +kernel

end EL.S88Paper
