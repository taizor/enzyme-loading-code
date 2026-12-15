/-
  Phase 09 (G): the conditional assembly of Theorem S88 on the 20-state transfer (the class rising at L - 1), and the
  remaining obligations as Lean propositions.

  * `C1U n W m u`: (C1) of the U class u (index < 1,716) against every U ratio of `Horig` at the cut L - 2 = m + 1,
    at (b, c) = (n_{m+2}, n_{m+3}).
  * `S88_assembly`: on every actual path with W ≥ W* (T = m + 4 ≥ 4), for every word of stored letters (first letter,
    m + 1 middle letters, a rise generator, a last generator; all 4,752 pairs), the class value is ≥ 0, provided
      (hU)  every U class outside the first family satisfies `C1U`, and
      (hFF) the class value of every word whose tail has a first-family U part is ≥ 0.
    The K and P terms are proved (`KP_nonneg_wstar`), zero tails and zero U parts are handled, and the U term of an
    f = 0 prefix vanishes (S82).  This is not Theorem S88: (hU) is proved for 44 U classes only (`C1U_44`), (hFF) for
    none; the passage from stored letters to arbitrary letters (cone, S55) and from the 20-state transfer to the
    determinant (level 3c) are not part of the statement.
  * `remaining_hU`: (hU) reduces to the 1,606 base, 8 split, 2 base4 and 32 vertex U classes other than the 44.
-/
import EnzymeLoadingLean.U44
import EnzymeLoadingLean.TailPart

namespace EL.S88Asm
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.PrefixKP EL.Tails EL.Cone EL.Path EL.Support EL.S82 EL.U44

/-- (C1) of the U class u (U class index u + 1 in `uOfC`) at the cut m + 1 -/
def C1U (n : ℕ → ℝ) (W : ℝ) (m : ℕ) (u : Nat) : Prop :=
  ∀ y ∈ Horig n W (m + 1),
    0 ≤ kEval (tv (n (m + 2)) (n (m + 3)) W) ((ct (gd TailData.uRepC u 0)).getD 0 []) +
      y.1 * kEval (tv (n (m + 2)) (n (m + 3)) W) ((ct (gd TailData.uRepC u 0)).getD 1 []) +
      y.2 * kEval (tv (n (m + 2)) (n (m + 3)) W) ((ct (gd TailData.uRepC u 0)).getD 2 [])

/-- the 44 certified U classes satisfy their obligation -/
theorem C1U_of_44 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (k : Nat) (hk : k < 44) :
    C1U n W m ((hint44.getD k default).2 - 1) := fun y hy => C1U_44 n hn m W hW k hk y hy

/-- **S88-CONDITIONAL-ASSEMBLY** -/
theorem S88_assembly (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent)
    (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 1)
    (hU : ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u)
    (hFF : ∀ r < 144, ∀ e < 33, pc r e ≠ 0 → gd TailData.uOfC (pc r e - 1) 0 ≠ 0 →
      gd EL.TailPart.uModeC (gd TailData.uOfC (pc r e - 1) 0 - 1) 9 = 4 →
      0 ≤ classVal n W F ws (riseL.getD r 0) (lastL.getD e 0)) :
    ∀ r < 144, ∀ e < 33, 0 ≤ classVal n W F ws (riseL.getD r 0) (lastL.getD e 0) := by
  intro r hr e he
  obtain ⟨hK, hP⟩ := KP_nonneg_wstar n hn m W hW F hF ws hws hlen r e hr he
  rw [S82_split]
  set t := fun x => realTail (riseL.getD r 0) (lastL.getD e 0) x (n (ws.length + 1)) (n (ws.length + 2)) W
  have hb : n (ws.length + 1) = n (m + 2) := by rw [hlen]
  have hc : n (ws.length + 2) = n (m + 3) := by rw [hlen]
  -- the U term
  suffices hUt : 0 ≤ Ut (pre n W F ws) t ∨ 0 ≤ classVal n W F ws (riseL.getD r 0) (lastL.getD e 0) by
    rcases hUt with h | h
    · linarith
    · rw [S82_split] at h; exact h
  by_cases hc0 : pc r e = 0
  · left
    have z : ∀ x, x < 3 → t (x + 1) = 0 := fun x hx => tail_vals_zero r e hr he hc0 _ _ W x (by omega)
    unfold Ut; rw [z 0 (by norm_num), z 1 (by norm_num), z 2 (by norm_num)]; simp
  have hk : pc r e - 1 < 2907 := by have := (tail_of_class r e hr he hc0).1; omega
  have tv' : ∀ x, x < 9 → t (x + 1) = kEval (tv (n (ws.length + 1)) (n (ws.length + 2)) W) ((ct (pc r e - 1)).getD x []) :=
    fun x hx => tail_vals r e hr he hc0 _ _ W x hx
  obtain ⟨uz, unz⟩ := u_facts _ hk
  by_cases hu0 : gd TailData.uOfC (pc r e - 1) 0 = 0
  · left
    have z : ∀ x, x < 3 → t (x + 1) = 0 := fun x hx => by rw [tv' x (by omega), uz hu0 x hx, kEval_nil]
    unfold Ut; rw [z 0 (by norm_num), z 1 (by norm_num), z 2 (by norm_num)]; simp
  by_cases hff : gd EL.TailPart.uModeC (gd TailData.uOfC (pc r e - 1) 0 - 1) 9 = 4
  · right; exact hFF r hr e he hc0 hu0 hff
  left
  have hule : gd TailData.uOfC (pc r e - 1) 0 ≤ 1716 := (unz hu0).1
  have hC := hU _ (by omega) hff
  -- the prefix side
  have hW' : 2 * PiT n ws.length - 3 ≤ W := by
    have h89 := (S89_all n m hn W hW).1
    have hP : PiT n (m + 1) = (n (m + 1) + 1) * PiT n m := PiT_succ n m
    have h4 := PiT_pos n hn m
    have hb1 := hn (m + 2); have hc1 := hn (m + 3); have ha1 := hn (m + 1)
    rw [hlen, hP]
    have : 3 * ((n (m + 1) + 1) * PiT n m) ≤ n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) * PiT n m := by
      have : 3 ≤ n (m + 2) * (n (m + 3) + 2) := by nlinarith
      have hp : 0 ≤ (n (m + 1) + 1) * PiT n m := by positivity
      nlinarith
    nlinarith
  rcases S82_U n hn W F hF ws hws hW' t with ⟨e1, -, -, hy, hUt⟩ | ⟨e1, hUt⟩
  · rw [hUt]
    have hr3 := (u_more _ hk hu0).1
    have h1 := tv' 0 (by norm_num); have h2 := tv' 1 (by norm_num); have h3 := tv' 2 (by norm_num)
    rw [hr3 0 (by norm_num)] at h1; rw [hr3 1 (by norm_num)] at h2; rw [hr3 2 (by norm_num)] at h3
    rw [hb, hc] at h1 h2 h3
    rw [hlen] at hy
    have := hC _ hy
    simp only at h1 h2 h3 this
    rw [h1, h2, h3]; linarith
  · rw [hUt]

/-- **S88-REMAINING-OBLIGATIONS** (U part): with the 44 proved, the obligation (hU) is equivalent to (C1) for the U
classes outside the first family and outside the 44 -/
theorem remaining_hU (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (h : ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → (∀ k < 44, (hint44.getD k default).2 - 1 ≠ u) → C1U n W m u) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u := by
  intro u hu hm
  by_cases h44 : ∃ k < 44, (hint44.getD k default).2 - 1 = u
  · obtain ⟨k, hk, rfl⟩ := h44; exact C1U_of_44 n hn m W hW k hk
  · push_neg at h44; exact h u hu hm h44

end EL.S88Asm
