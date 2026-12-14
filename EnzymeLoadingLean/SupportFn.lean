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

/-! ## Phase 04 (D2): the abstract Bellman lemma for affine transfers -/

namespace EL.Support
open Finset

/-- an affine map of the plane v ↦ A v + b -/
structure Aff where
  a11 : ℝ
  a12 : ℝ
  a21 : ℝ
  a22 : ℝ
  b1 : ℝ
  b2 : ℝ

def Aff.app (f : Aff) (v : Row) : Row := (f.a11 * v.1 + f.a12 * v.2 + f.b1, f.a21 * v.1 + f.a22 * v.2 + f.b2)
/-- the transpose of the linear part, applied to a direction -/
def Aff.adj (f : Aff) (u : Row) : Row := (f.a11 * u.1 + f.a21 * u.2, f.a12 * u.1 + f.a22 * u.2)
def Aff.off (f : Aff) : Row := (f.b1, f.b2)

theorem ip_app (f : Aff) (u v : Row) : ip u (f.app v) = ip (f.adj u) v + ip u f.off := by
  simp only [ip, Aff.app, Aff.adj, Aff.off]; ring

/-- one transfer step: the union of the images of H under finitely many affine maps -/
noncomputable def transfer (H : Finset Row) (maps : Finset Aff) : Finset Row := maps.biUnion (fun f => H.image f.app)

theorem transfer_nonempty (H : Finset Row) (maps : Finset Aff) (hH : H.Nonempty) (hm : maps.Nonempty) :
    (transfer H maps).Nonempty := by
  obtain ⟨f, hf⟩ := hm; obtain ⟨v, hv⟩ := hH
  exact ⟨f.app v, Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_image_of_mem _ hv⟩⟩

/-- **Bellman lemma**: h_{∪_f f(H)}(u) = max_f (h_H(Aᵀ_f u) + ⟨u, b_f⟩), for any nonempty finite H and maps. -/
theorem bellman (H : Finset Row) (maps : Finset Aff) (hH : H.Nonempty) (hm : maps.Nonempty) (u : Row) :
    h (transfer H maps) (transfer_nonempty H maps hH hm) u =
      maps.sup' hm (fun f => h H hH (f.adj u) + ip u f.off) := by
  apply le_antisymm
  · apply h_le; intro v' hv'
    obtain ⟨f, hf, hv'⟩ := Finset.mem_biUnion.1 hv'
    obtain ⟨v, hv, hfv⟩ := Finset.mem_image.1 hv'
    subst hfv
    have h1 : ip u (f.app v) = ip (f.adj u) v + ip u f.off := ip_app f u v
    have h2 : ip (f.adj u) v ≤ h H hH (f.adj u) := le_h H hH (f.adj u) v hv
    have h3 : h H hH (f.adj u) + ip u f.off ≤ maps.sup' hm (fun g => h H hH (g.adj u) + ip u g.off) :=
      Finset.le_sup' (fun g : Aff => h H hH (g.adj u) + ip u g.off) hf
    rw [h1]; exact le_trans (add_le_add h2 le_rfl) h3
  · apply Finset.sup'_le; intro f hf
    obtain ⟨v, hv, hveq⟩ := exists_h H hH (f.adj u)
    have h1 : ip u (f.app v) = ip (f.adj u) v + ip u f.off := ip_app f u v
    have hmem : f.app v ∈ transfer H maps := Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_image_of_mem _ hv⟩
    have h2 := le_h (transfer H maps) (transfer_nonempty H maps hH hm) u (f.app v) hmem
    rw [hveq, ← h1]; exact h2

/-- iterated transfer H_t (the reachable sets of a letter set applied t times) and their nonemptiness -/
noncomputable def reach (H0 : Finset Row) (maps : Finset Aff) : ℕ → Finset Row
  | 0 => H0
  | t + 1 => transfer (reach H0 maps t) maps

theorem reach_nonempty (H0 : Finset Row) (maps : Finset Aff) (hH : H0.Nonempty) (hm : maps.Nonempty) :
    ∀ t, (reach H0 maps t).Nonempty
  | 0 => hH
  | t + 1 => transfer_nonempty _ _ (reach_nonempty H0 maps hH hm t) hm

/-- a letter of the S64 type: v ↦ g v + (b1, b2) (scalar linear part g, offset the letter vector) -/
def scal (g b1 b2 : ℝ) : Aff := ⟨g, 0, 0, g, b1, b2⟩

theorem scal_adj (g b1 b2 : ℝ) (u : Row) : (scal g b1 b2).adj u = g • u := by
  ext <;> simp [scal, Aff.adj]

/-- h_H(g u) = |g| h_H(sign(g) u) -/
theorem h_scale (H : Finset Row) (hH : H.Nonempty) (g : ℝ) (u : Row) :
    h H hH (g • u) = |g| * h H hH (if 0 ≤ g then u else -u) := by
  split_ifs with hg
  · rw [abs_of_nonneg hg]; exact h_smul H hH g hg u
  · have : g • u = (-g) • (-u) := by rw [neg_smul, smul_neg, neg_neg]
    rw [this, abs_of_neg (lt_of_not_ge hg)]; exact h_smul H hH (-g) (by linarith [lt_of_not_ge hg]) (-u)

/-- **the per-tier recursion of Lemma S64, abstract form**: for letters v ↦ g_l v + b_l,
h_{t+1}(u) = max_l (⟨u, b_l⟩ + |g_l| h_t(sign(g_l) u)).  The concrete letter database of tiers is NOT transcribed. -/
theorem S64_step_abstract (H : Finset Row) (maps : Finset Aff) (hH : H.Nonempty) (u : Row) :
    ∀ f ∈ maps, ∀ g b1 b2, f = scal g b1 b2 →
      h H hH (f.adj u) + ip u f.off = ip u (b1, b2) + |g| * h H hH (if 0 ≤ g then u else -u) := by
  intro f _ g b1 b2 hf
  subst hf
  rw [scal_adj, h_scale]; simp [scal, Aff.off]; ring

/-- the base set H_0 of Lemma S64 (9 points; review/tests/test_premises.py, verify_premises.py) -/
noncomputable def H0 (n0 : ℝ) : Finset Row :=
  {(0, 0), (n0, -n0), (-n0, n0), (1, 0), (0, 1), (n0 + 1, -n0), (-n0, n0 + 1), (1 - n0, n0), (n0, 1 - n0)}

theorem H0_nonempty (n0 : ℝ) : (H0 n0).Nonempty := ⟨(0, 0), by simp [H0]⟩

/-- mirror symmetry of H_0: (x, y) ∈ H_0 ⇒ (y, x) ∈ H_0 -/
theorem H0_mirror (n0 : ℝ) (v : Row) (hv : v ∈ H0 n0) : (v.2, v.1) ∈ H0 n0 := by
  simp only [H0, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **DIAG, base tier**: h_0(±(1,1)) ≤ Π_0 - 1 = n_0 (n_0 ≥ 1) -/
theorem DIAG_base (n0 : ℝ) (hn0 : 1 ≤ n0) :
    h (H0 n0) (H0_nonempty n0) (1, 1) ≤ n0 ∧ h (H0 n0) (H0_nonempty n0) (-1, -1) ≤ n0 := by
  constructor <;> apply h_le <;> intro v hv <;>
    simp only [H0, Finset.mem_insert, Finset.mem_singleton] at hv <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ip] <;> linarith

end EL.Support
