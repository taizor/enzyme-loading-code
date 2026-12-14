/-
  Phase 02 (preparation for Phase 03): the 8 pieces cover every point.

  For any values of d1, d2 there is a piece k < 8 whose three constraints (the signed moduli m1, m2 >= 0 and
  M - m >= 0) hold.  This is a general lemma (no certificate); with it, the per-piece statements of a U part
  give, at every point where the constraints G hold, the inequality s_f - bnd_k >= 0 for the piece k that
  contains the point.  The remaining analytic step, h_{L-2} <= bnd_k (Lemma S68 claim, Lemma S64, DIAG), is not
  formalized yet.
-/
import EnzymeLoadingLean.S88Fast

namespace EL.S88
open Expr

theorem piece_cover (d1 d2 X Z P : Expr) (par : Bool) (x : Nat → ℝ) :
    ∃ k < 8, ∀ g ∈ (pieceOfIndex d1 d2 X Z P par k).2, 0 ≤ g.eval x := by
  rcases le_total 0 (d1.eval x) with h1 | h1 <;> rcases le_total 0 (d2.eval x) with h2 | h2
  · rcases le_total (d2.eval x) (d1.eval x) with h3 | h3
    · exact ⟨0, by norm_num, by simp [pieceOfIndex, piece, sgn]; exact ⟨h1, h2, by linarith⟩⟩
    · exact ⟨1, by norm_num, by simp [pieceOfIndex, piece, sgn]; exact ⟨h1, h2, by linarith⟩⟩
  · rcases le_total (-d2.eval x) (d1.eval x) with h3 | h3
    · exact ⟨2, by norm_num, by simp [pieceOfIndex, piece, sgn]; exact ⟨h1, h2, by linarith⟩⟩
    · exact ⟨3, by norm_num, by simp [pieceOfIndex, piece, sgn]; exact ⟨h1, h2, by linarith⟩⟩
  · rcases le_total (d2.eval x) (-d1.eval x) with h3 | h3
    · exact ⟨4, by norm_num, by simp [pieceOfIndex, piece, sgn]; exact ⟨h1, h2, by linarith⟩⟩
    · exact ⟨5, by norm_num, by simp [pieceOfIndex, piece, sgn]; exact ⟨h1, h2, by linarith⟩⟩
  · rcases le_total (-d2.eval x) (-d1.eval x) with h3 | h3
    · exact ⟨6, by norm_num, by simp [pieceOfIndex, piece, sgn]; exact ⟨h1, h2, by linarith⟩⟩
    · exact ⟨7, by norm_num, by simp [pieceOfIndex, piece, sgn]; exact ⟨h1, h2, by linarith⟩⟩

/-- For a U part with (C1) in every piece: wherever the region variables and the constraints G are >= 0, some
piece contains the point and its target s_f - bnd_k is >= 0. -/
theorem C1_covered (u : Expr → Expr → Expr → Expr → Expr × Expr × Expr) (todd : Bool)
    (hC1 : ∀ k < 8, ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (∀ g ∈ (stmt u todd k).2, 0 ≤ g.eval x) →
      0 ≤ (stmt u todd k).1.eval x)
    (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) (hG : ∀ g ∈ formsG todd, 0 ≤ g.eval x) :
    ∃ k < 8, (∀ g ∈ (stmt u todd k).2, 0 ≤ g.eval x) ∧ 0 ≤ (stmt u todd k).1.eval x := by
  obtain ⟨k, hk, hpc⟩ := piece_cover (-(u (1 + A) (1 + B) (1 + C) (formsW todd)).2.1)
    (-(u (1 + A) (1 + B) (1 + C) (formsW todd)).2.2) (L2 todd).1 (L2 todd).2.1 (L2 todd).2.2.1 (L2 todd).2.2.2 x
  have hB : ∀ g ∈ (stmt u todd k).2, 0 ≤ g.eval x := by
    rw [stmt_unfold]
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hG g hg
    · exact hpc g hg
  exact ⟨k, hk, hB, hC1 k hk x hx hB⟩

end EL.S88
