/-
  Phase 09 (A1): from the realizable positions of a tier (`EL.Hull.TierPos`, `Realizable`) to the slot variables of the
  local letters, and the translated form of Lemma S55 for single letters and for words.

  A slot selection σ says at which position block of the tier (a form T_k or a complex) the i-th variable of a local
  monomial sits.  The slot vector puts n, W into variables 0, 1, the coordinates of the selected positions into the
  slots y₀..y₃ (variables 2..9) and the top form κ into variables 10, 11 (the last tier has no κ block; there the
  variables 10, 11 are set to 0 and are not read by the template).

  The first and middle tiers depend on y − κ (translation of every position, κ included: `S55_translate`); the last
  tier depends on y alone and is translated in y₀..y₃ only (`S55_translate_last`).  The common translation c comes from
  `realizable_to_correlated`, the hull from `correlated_in_hull`.
  Not here: the derivation of the local templates from the network matrix (level 3c).
-/
import EnzymeLoadingLean.Glue

namespace EL.TierLink
open EL EL.S88 EL.Deriv EL.Cone EL.LGen
open EL.Hull (TierPos Realizable IndepHull translate tri realizable_to_correlated correlated_in_hull)
abbrev Row := EL.Support.Row

/-- a position block of a tier with n steps: a form T_k (k ≤ n) or a complex at step k < n -/
inductive Blk (n : ℕ) where
  | form (k : Fin (n + 1))
  | cpx (k : Fin n)

/-- the position of a block -/
def blkPos {n : ℕ} (P : TierPos n) : Blk n → Row
  | .form k => P.form k
  | .cpx k => P.cpx k

/-- the slot vector of a selection σ (slots 0..3) with the top-form value `kap` in variables 10, 11 -/
noncomputable def slotVec (n : ℕ) (W : ℝ) (P : TierPos n) (σ : ℕ → Blk n) (kap : Row) : ℕ → ℝ := fun v =>
  if v = 0 then (n : ℝ) else if v = 1 then W
  else if 2 ≤ v ∧ v < 10 then (if v % 2 = 0 then (blkPos P (σ ((v - 2) / 2))).1 else (blkPos P (σ ((v - 2) / 2))).2)
  else if v = 10 then kap.1 else if v = 11 then kap.2 else 0

theorem slotVec_y (n : ℕ) (W : ℝ) (P : TierPos n) (σ : ℕ → Blk n) (kap : Row) (s : ℕ) (hs : s ≤ 3) :
    slotVec n W P σ kap (2 + 2 * s) = (blkPos P (σ s)).1 ∧ slotVec n W P σ kap (3 + 2 * s) = (blkPos P (σ s)).2 := by
  have h1 : (2 + 2 * s - 2) / 2 = s := by omega
  have h2 : (3 + 2 * s - 2) / 2 = s := by omega
  constructor
  · simp only [slotVec]; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_pos (by omega), h1]
  · simp only [slotVec]; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_neg (by omega), h2]

theorem slotVec_k (n : ℕ) (W : ℝ) (P : TierPos n) (σ : ℕ → Blk n) (kap : Row) :
    slotVec n W P σ kap (2 + 2 * 4) = kap.1 ∧ slotVec n W P σ kap (3 + 2 * 4) = kap.2 := by
  constructor <;> simp [slotVec]

/-- every selected block of a translated tier lies in the hull -/
theorem blk_hull {n : ℕ} (P : TierPos n) (c : Row) (h : IndepHull n (translate n P c)) (b : Blk n) :
    tri n (blkPos P b + c) := by
  cases b with
  | form k => exact h.1 k
  | cpx k => exact h.2.1 k

/-- **TierPos → S55, first and middle tiers**: for realizable positions and any slot selection, the local letter at
the actual positions (κ = the top form) lies in the cone of the generators. -/
theorem S55_tier (t : ℕ) (ht : t < 2) (vl : List (ℕ × ℕ)) (hvl : vl ∈ monomials t) (n : ℕ) (W : ℝ)
    (hn : 1 ≤ (n : ℝ)) (hW : 2 * (n : ℝ) - 1 ≤ W) (P : TierPos n) (hP : Realizable n P) (σ : ℕ → Blk n) :
    InCone {G | ∃ g ∈ gensOf t, G = mat (letterOf t g) n W} (rMat t vl (slotVec n W P σ P.kappa)) := by
  obtain ⟨c, hc⟩ := realizable_to_correlated n P hP
  have hh := correlated_in_hull n _ hc
  refine S55_translate t ht vl hvl n W hn hW _ (by simp [slotVec]) (by simp [slotVec]) c (fun s hs => ?_)
  rcases (show s ≤ 3 ∨ s = 4 by omega) with h | rfl
  · obtain ⟨e1, e2⟩ := slotVec_y n W P σ P.kappa s h
    rw [e1, e2]; exact blk_hull P c hh (σ s)
  · obtain ⟨e1, e2⟩ := slotVec_k n W P σ P.kappa
    rw [e1, e2]; exact hh.2.2

/-- **TierPos → S55, last tier**: the positions y₀..y₃ are translated, the template has no κ block. -/
theorem S55_tier_last (vl : List (ℕ × ℕ)) (hvl : vl ∈ monomials 2) (n : ℕ) (W : ℝ)
    (hn : 1 ≤ (n : ℝ)) (hW : 2 * (n : ℝ) - 1 ≤ W) (P : TierPos n) (hP : Realizable n P) (σ : ℕ → Blk n) :
    InCone {G | ∃ g ∈ gensOf 2, G = mat (letterOf 2 g) n W} (rMat 2 vl (slotVec n W P σ 0)) := by
  obtain ⟨c, hc⟩ := realizable_to_correlated n P hP
  have hh := correlated_in_hull n _ hc
  refine S55_translate_last vl hvl n W hn hW _ (by simp [slotVec]) (by simp [slotVec]) c (fun s hs => ?_) ?_
  · obtain ⟨e1, e2⟩ := slotVec_y n W P σ 0 s hs
    rw [e1, e2]; exact blk_hull P c hh (σ s)
  · have e1 : slotVec n W P σ 0 10 = 0 := by simp [slotVec]
    have e2 : slotVec n W P σ 0 11 = 0 := by simp [slotVec]
    rw [e1, e2]; exact ⟨le_rfl, le_rfl, by norm_num⟩

/-- one letter of a word at actual positions: tier type, monomial, number of steps, positions, slot selection -/
structure LetterAt where
  t : ℕ
  vl : List (ℕ × ℕ)
  n : ℕ
  P : TierPos n
  σ : ℕ → Blk n

/-- the real letter of an item at its actual positions (κ = the top form, none on the last tier) -/
noncomputable def LetterAt.realMat (q : LetterAt) (W : ℝ) : Matrix (Fin 20) (Fin 20) ℝ :=
  rMat q.t q.vl (slotVec q.n W q.P q.σ (if q.t = 2 then 0 else q.P.kappa))

theorem LetterAt.inCone (q : LetterAt) (W : ℝ) (ht : q.t < 3) (hvl : q.vl ∈ monomials q.t) (hn : 1 ≤ (q.n : ℝ))
    (hW : 2 * (q.n : ℝ) - 1 ≤ W) (hP : Realizable q.n q.P) :
    InCone {G | ∃ g ∈ gensOf q.t, G = mat (letterOf q.t g) q.n W} (q.realMat W) := by
  unfold LetterAt.realMat
  rcases (show q.t < 2 ∨ q.t = 2 by omega) with h | h
  · rw [if_neg (by omega)]; exact S55_tier q.t h q.vl hvl q.n W hn hW q.P hP q.σ
  · rw [if_pos h]; revert hvl; rw [h]; intro hvl; exact S55_tier_last q.vl hvl q.n W hn hW q.P hP q.σ

/-- **S55 for words at actual positions**: if every letter of a word is a local monomial of its tier at realizable
positions (each tier with its own translation), the product lies in the word cone of the generators. -/
theorem S55_translated_word (W : ℝ) (items : List LetterAt)
    (h : ∀ q ∈ items, q.t < 3 ∧ q.vl ∈ monomials q.t ∧ 1 ≤ (q.n : ℝ) ∧ 2 * (q.n : ℝ) - 1 ≤ W ∧ Realizable q.n q.P) :
    InCone (wordSetL (items.map (fun q => {G | ∃ g ∈ gensOf q.t, G = mat (letterOf q.t g) q.n W})))
      (items.map (fun q => q.realMat W)).prod := by
  have := word_inConeL (items.map (fun q => ({G | ∃ g ∈ gensOf q.t, G = mat (letterOf q.t g) q.n W}, q.realMat W)))
    (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := h q hq
      exact q.inCone W h1 h2 h3 h4 h5)
  simpa [List.map_map, Function.comp_def] using this

end EL.TierLink
