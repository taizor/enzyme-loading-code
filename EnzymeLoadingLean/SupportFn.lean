/-
  Phase 03 (Priority D1): the support function of a finite set of U rows, h(u) = max_{v ∈ H} ⟨u, v⟩, with
  general properties.  Lemma S64 (Bellman recursion), Lemma S68 and DIAG are NOT formalized yet.
-/
import Mathlib

namespace EL.Support
open Finset

/-- U rows in the plane (the two U coordinates) -/
abbrev Row := ℝ × ℝ

def ip (u v : Row) : ℝ := u.1 * v.1 + u.2 * v.2

/-- h_H(u) = max_{v ∈ H} ⟨u, v⟩ for a nonempty finite set H -/
noncomputable def h (H : Finset Row) (hH : H.Nonempty) (u : Row) : ℝ := H.sup' hH (fun v => ip u v)

theorem le_h (H : Finset Row) (hH : H.Nonempty) (u v : Row) (hv : v ∈ H) : ip u v ≤ h H hH u :=
  Finset.le_sup' (fun v => ip u v) hv

theorem h_le (H : Finset Row) (hH : H.Nonempty) (u : Row) (b : ℝ) (hb : ∀ v ∈ H, ip u v ≤ b) : h H hH u ≤ b :=
  Finset.sup'_le hH _ hb

theorem exists_h (H : Finset Row) (hH : H.Nonempty) (u : Row) : ∃ v ∈ H, h H hH u = ip u v :=
  Finset.exists_mem_eq_sup' hH _

/-- positive homogeneity -/
theorem h_smul (H : Finset Row) (hH : H.Nonempty) (t : ℝ) (ht : 0 ≤ t) (u : Row) :
    h H hH (t • u) = t * h H hH u := by
  apply le_antisymm
  · apply h_le; intro v hv
    have := le_h H hH u v hv
    simp only [ip, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *; nlinarith
  · obtain ⟨v, hv, hveq⟩ := exists_h H hH u
    rw [hveq]
    have := le_h H hH (t • u) v hv
    simp only [ip, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *; nlinarith

/-- subadditivity -/
theorem h_add_le (H : Finset Row) (hH : H.Nonempty) (u u' : Row) : h H hH (u + u') ≤ h H hH u + h H hH u' := by
  apply h_le; intro v hv
  have h1 := le_h H hH u v hv; have h2 := le_h H hH u' v hv
  simp only [ip, Prod.fst_add, Prod.snd_add] at *; nlinarith

/-- invariance under a symmetry of H (e.g. the mirror (x, y) ↦ (y, x)) applied to both H and u -/
theorem h_mirror (H : Finset Row) (hH : H.Nonempty) (hsym : ∀ v ∈ H, (v.2, v.1) ∈ H) (u : Row) :
    h H hH (u.2, u.1) = h H hH u := by
  apply le_antisymm
  · apply h_le; intro v hv
    have := le_h H hH u (v.2, v.1) (hsym v hv); simp only [ip] at *; linarith
  · apply h_le; intro v hv
    have := le_h H hH (u.2, u.1) (v.2, v.1) (hsym v hv); simp only [ip] at *; linarith

end EL.Support
