/-
  **Flux directions and affinities.**  Tiers with one kinase K and one phosphatase F.

  Let J be the net flux of a step.  Its effective one-way fluxes are a + J (up) and a (down) for the kinase, b and b + J for the phosphatase, so
      z' - z = c (z_K - z_F),   c = J / (a + b + J).
  Forward fluxes are 0 < c < 1.  If the step has the affinity η, (a + J)(b + J) = e^η a b, then 0 < c ≤ tanh (η/4), with equality for a = b.
  `step_two`, `unsafe_dir`: the two directions of this dictionary.
-/
import EnzymeLoadingLean.Modules
import EnzymeLoadingLean.Corollaries

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

variable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] {A : Arch τ ε}

theorem sum_two {t : τ} {i : Fin (A.n t)} {e p : A.Free} (h : A.act t i = {e, p}) (he : e ∈ A.act t i) (hp : p ∈ A.act t i) (hne : e ≠ p) (f : A.act t i → ℝ) : ∑ j, f j = f ⟨e, he⟩ + f ⟨p, hp⟩ := by
  refine Fintype.sum_eq_add _ _ (fun h => hne (congrArg Subtype.val h)) (fun j hj => ?_)
  have := (Finset.ext_iff.1 h j.1).1 j.2
  rw [mem_insert, mem_singleton] at this
  exact (this.elim (fun h => hj.1 (Subtype.ext h)) (fun h => hj.2 (Subtype.ext h))).elim

/-- **a step with two enzymes**: J the net flux, a and b the effective backward fluxes of the two enzymes -/
theorem step_two {w : A.Re → ℝ} {z : A.Free → ℝ} {q : A.Cpx → ℝ} (H : Tan w z q) {t : τ} {i : Fin (A.n t)} {e p : A.Free} (h : A.act t i = {e, p}) (he : e ∈ A.act t i) (hp : p ∈ A.act t i) (hne : e ≠ p) :
    ∃ J a b : ℝ, 0 < a ∧ 0 < b ∧ 0 < a + J ∧ 0 < b + J ∧ J = w (⟨t, i, e, he⟩, 0) - w (⟨t, i, e, he⟩, 1) ∧
      a + J = A.up w ⟨t, i, e, he⟩ ∧ a = A.down w ⟨t, i, e, he⟩ ∧ b = A.up w ⟨t, i, p, hp⟩ ∧ b + J = A.down w ⟨t, i, p, hp⟩ ∧
      z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩) = J / (a + b + J) * (z e - z p) := by
  have pos := H.pos
  have pu : ∀ c, 0 < A.up w c := fun c => div_pos (mul_pos (pos _) (pos _)) (add_pos (pos _) (pos _))
  have pd : ∀ c, 0 < A.down w c := fun c => div_pos (mul_pos (pos _) (pos _)) (add_pos (pos _) (pos _))
  have b := H.bal t i; have s := H.step t i
  rw [sum_two h he hp hne] at b s
  have n1 := (H.net ⟨t, i, e, he⟩).1
  refine ⟨w (⟨t, i, e, he⟩, 0) - w (⟨t, i, e, he⟩, 1), A.down w ⟨t, i, e, he⟩, A.up w ⟨t, i, p, hp⟩, pd _, pu _, by rw [n1]; linarith [pu ⟨t, i, e, he⟩], by rw [n1]; linarith [pd ⟨t, i, p, hp⟩], rfl, by rw [n1]; ring, rfl, rfl, by rw [n1]; linarith, ?_⟩
  have hs : 0 < A.down w ⟨t, i, e, he⟩ + A.up w ⟨t, i, p, hp⟩ + (w (⟨t, i, e, he⟩, 0) - w (⟨t, i, e, he⟩, 1)) := by rw [n1]; linarith [pu ⟨t, i, e, he⟩, pu ⟨t, i, p, hp⟩]
  rw [div_mul_eq_mul_div, eq_div_iff hs.ne', n1]
  have b' : A.down w ⟨t, i, p, hp⟩ = A.up w ⟨t, i, e, he⟩ - A.down w ⟨t, i, e, he⟩ + A.up w ⟨t, i, p, hp⟩ := by linarith
  rw [b'] at s
  linear_combination -s

/-- **a state from the numbers c** -/
theorem unsafe_dir (K F : τ → A.Free) (hact : ∀ t i, A.act t i = {K t, F t}) (hne : ∀ t, K t ≠ F t) (W : ℝ) (hW : 0 < W) (z : A.Free → ℝ) (c : (t : τ) → Fin (A.n t) → ℝ)
    (hc : ∀ t i, 0 < c t i ∧ c t i < 1) (hz : ∀ t i, z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩) = c t i * (z (K t) - z (F t)))
    (d : τ → A.Free → Prop) (hF : ∀ l, A.Forced W z d l) (hn0 : ∃ f, z f ≠ 0) (W0 : ℝ) (hW0 : 0 < W0) (hsafe : A.Safe (1 / W0)) :
    ∃ (k : A.Re → ℝ) (x : A.Sp → ℝ), A.net.PosSteadyState k x ∧ x ∈ A.Om W ∧ (-1 : ℝ) ^ A.net.rank * er (A.net.jac k x) A.net.rank < 0 ∧ A.PosFlux K k x ∧
      ∀ C : A.Cpx, (A.enz C = K C.1 → A.net.rate k x (C, 0) * A.net.rate k x (C, 2) * (1 - c C.1 C.2.1) = A.net.rate k x (C, 1) * A.net.rate k x (C, 3) * (1 + c C.1 C.2.1)) ∧
        (A.enz C = F C.1 → A.net.rate k x (C, 0) * A.net.rate k x (C, 2) * (1 + c C.1 C.2.1) = A.net.rate k x (C, 1) * A.net.rate k x (C, 3) * (1 - c C.1 C.2.1)) := by
  let φ : A.Cpx → ℝ := fun C => if A.enz C = K C.1 then (1 + c C.1 C.2.1) / 2 else (1 - c C.1 C.2.1) / 2
  let β : A.Cpx → ℝ := fun C => if A.enz C = K C.1 then (1 - c C.1 C.2.1) / 2 else (1 + c C.1 C.2.1) / 2
  have mK : ∀ t i, K t ∈ A.act t i := fun t i => by rw [hact]; simp
  have mF : ∀ t i, F t ∈ A.act t i := fun t i => by rw [hact]; simp
  have e1 : ∀ t i, φ ⟨t, i, K t, mK t i⟩ = (1 + c t i) / 2 ∧ β ⟨t, i, K t, mK t i⟩ = (1 - c t i) / 2 := fun t i => ⟨ite_eq_left rfl, ite_eq_left rfl⟩
  have e2 : ∀ t i, φ ⟨t, i, F t, mF t i⟩ = (1 - c t i) / 2 ∧ β ⟨t, i, F t, mF t i⟩ = (1 + c t i) / 2 := fun t i => ⟨ite_eq_right (hne t).symm, ite_eq_right (hne t).symm⟩
  obtain ⟨k, x, a1, a2, a3, a4⟩ := unsafe_flux W hW z φ β (fun C => by have := hc C.1 C.2.1; simp only [φ]; split_ifs <;> linarith) (fun C => by have := hc C.1 C.2.1; simp only [β]; split_ifs <;> linarith)
    (fun t i => by rw [← univ_eq_attach, sum_two (hact t i) (mK t i) (mF t i) (hne t), (e1 t i).1, (e1 t i).2, (e2 t i).1, (e2 t i).2]; ring)
    (fun t i => by rw [← univ_eq_attach, sum_two (hact t i) (mK t i) (mF t i) (hne t), (e1 t i).1, (e1 t i).2, (e2 t i).1, (e2 t i).2]; linear_combination -hz t i)
    d hF hn0 W0 hW0 hsafe
  refine ⟨k, x, a1, a2, a3, fun C hC => ?_, fun C => ⟨fun hC => ?_, fun hC => ?_⟩⟩
  · have := (a4 C).1; have h := hc C.1 C.2.1
    simp only [φ, β, ite_eq_left hC] at this; linarith
  · have := (a4 C).2; simp only [φ, β, ite_eq_left hC] at this; linarith
  · have := (a4 C).2; simp only [φ, β, ite_eq_right (show A.enz C ≠ K C.1 from hC ▸ (hne _).symm)] at this; linarith

/-! ### Theorem 13: forward fluxes -/

section
variable (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t)

theorem act2 (t : Fin 2) (i) : (net20 2 two_pos n hn).act t i = {kin2 n hn t, pho2 n hn t} := by
  have mem := mem_shared 2 (fun _ => True) (fun _ => False) True
  ext f
  refine (mem_act t i f).trans ?_
  rw [mem_insert, mem_singleton]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨h, rfl⟩)
    · rcases e with e | e | e
      · exact Or.inr rfl
      · exact e.2.elim
      · have h0 : t = 0 := Fin.ext (((mem t).2.2 e).1 he)
        subst h0; exact Or.inl rfl
    · obtain rfl : t = 1 := Fin.ext (by have := t.2; simp only [Fin.val_one]; omega)
      exact Or.inl rfl
  · rintro (rfl | rfl)
    · by_cases h0 : t = 0
      · subst h0; exact Or.inl ⟨.inr (.inr ⟨(), trivial⟩), ((mem 0).2.2 _).2 rfl, rfl⟩
      · obtain rfl : t = 1 := by omega
        exact Or.inr ⟨one_pos, rfl⟩
    · exact Or.inl ⟨.inl (), (mem _).1.2 trivial, rfl⟩
theorem ne2 (t : Fin 2) : kin2 n hn t ≠ pho2 n hn t := by unfold kin2 pho2; split_ifs <;> simp

/-- the numbers of two tiers with forward fluxes; P = 1; the top form of the first tier is its greatest form if K ≥ 1 and its least one if K ≤ 1 -/
theorem fwd_core (N M ω K l0 h0 a l1 h1 : ℝ) (hN : 1 ≤ N) (hM : 1 ≤ M) (hω : M * (N + 2) ≤ ω) (m0 : l0 ≤ a ∧ a ≤ h0) (m1 : l1 ≤ h1)
    (w0 : ∀ u v : ℝ, u < v → (u ≤ K ∧ K ≤ v) → (u ≤ 1 ∧ 1 ≤ v) → h0 - l0 < N * (v - u)) (w1 : ∀ u v : ℝ, u < v → (u ≤ a ∧ a ≤ v) → (u ≤ 1 ∧ 1 ≤ v) → h1 - l1 < M * (v - u))
    (g1 : 1 ≤ K → a = h0) (g2 : K ≤ 1 → a = l0) (sK : Sr ω l0 h0 K)
    (cl : ∀ cP c0 c1 : Prop, (l0 ≤ 0 → 0 ≤ h0 → c0) → (l1 ≤ 0 → 0 ≤ h1 → c1) → (cP → h0 < 0 → -h0 ≤ 1 → c0) → (cP → h1 < 0 → -h1 ≤ 1 → c1) → (c0 → l0 ≤ -ω → cP) → (c1 → l1 ≤ -ω → cP) →
      (c0 → Er l1 h1 a → c1) → (c1 → Sr ω l1 h1 a → c0) → cP ∧ c0 ∧ c1) : False := by
  have hω1 : M * N + 2 * M ≤ ω := by linarith
  have MN : N ≤ M * N := by nlinarith
  have MN' : M ≤ M * N := by nlinarith
  have ω0 : 0 < ω := by linarith
  -- some tier is explained by itself or by P
  have anchor : (l0 ≤ 0 ∧ 0 ≤ h0) ∨ (h0 < 0 ∧ -h0 ≤ 1) ∨ (l1 ≤ 0 ∧ 0 ≤ h1) ∨ (h1 < 0 ∧ -h1 ≤ 1) := by
    by_contra h; push Not at h
    obtain ⟨a1, a2, a3, a4⟩ := h
    exact (cl True False False (fun p q => absurd q (not_le.2 (a1 p))) (fun p q => absurd q (not_le.2 (a3 p))) (fun _ p q => absurd q (not_le.2 (a2 p))) (fun _ p q => absurd q (not_le.2 (a4 p)))
      (fun h => h.elim) (fun h => h.elim) (fun h => h.elim) (fun h => h.elim)).2.1
  have low : l0 ≤ -ω ∨ l1 ≤ -ω := by
    by_contra h
    exact (cl False True True (fun _ _ => trivial) (fun _ _ => trivial) (fun h => h.elim) (fun h => h.elim) (fun _ q => h (Or.inl q)) (fun _ q => h (Or.inr q)) (fun _ _ => trivial) (fun _ _ => trivial)).1
  have w1a : a < 1 → h1 - l1 < M * (1 - a) := fun h => w1 a 1 h ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩
  have w1b : 1 < a → h1 - l1 < M * (a - 1) := fun h => w1 1 a h ⟨h.le, le_rfl⟩ ⟨le_rfl, h.le⟩
  have w1c : a = 1 → h1 - l1 < M := fun h => by have := w1 0 1 one_pos ⟨by linarith, h.le⟩ ⟨zero_le_one, le_rfl⟩; linarith
  rcases lt_or_ge 1 K with hK | hK
  · -- K > 1: the first tier is negative and low, the second positive
    have ea := g1 hK.le
    have w := w0 1 K hK ⟨hK.le, le_rfl⟩ ⟨le_rfl, hK.le⟩
    have s : l0 ≤ -(ω * K) := by rcases sK with h | h <;> linarith [h.1, h.2]
    have a1 : a < -N := by nlinarith
    have w' := w1a (by linarith)
    have h1' : ω * -a ≤ h1 := by
      -- otherwise nothing explains the first tier
      by_contra hc
      have r := cl (l1 ≤ -ω) False ((l1 ≤ 0 ∧ 0 ≤ h1) ∨ (l1 ≤ -ω ∧ h1 < 0 ∧ -h1 ≤ 1)) (fun p q => by linarith) (fun p q => Or.inl ⟨p, q⟩) (fun _ p q => by linarith) (fun h p q => Or.inr ⟨h, p, q⟩)
        (fun h => h.elim) (fun _ h => h) (fun h => h.elim) (fun _ h => by rcases h with h | h <;> [linarith [h.1]; exact hc (by linarith [h.2])])
      exact r.2.1
    have p : 0 < l1 := by nlinarith
    rcases anchor with h | h | h | h <;> linarith [h.1, h.2]
  · have ea := g2 hK
    have w : K < 1 → h0 - l0 < N * (1 - K) := fun h => w0 K 1 h ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩
    have w'' : h0 - l0 < N * (2 - K) := by have := w0 K 2 (by linarith) ⟨le_rfl, by linarith⟩ ⟨hK, by linarith⟩; linarith
    rcases lt_or_ge 1 a with ha | ha
    · -- a > 1: the first tier is positive, only the second explains it, and it is negative
      have w' := w1b ha
      by_cases hc : l1 ≤ -(ω * a)
      · have p : h1 < -1 := by nlinarith
        rcases anchor with h | h | h | h <;> linarith [h.1, h.2]
      · have r := cl True False True (fun p _ => by linarith) (fun _ _ => trivial) (fun _ p _ => by linarith) (fun _ _ _ => trivial) (fun h => h.elim) (fun _ _ => trivial) (fun h => h.elim)
          (fun _ h => by rcases h with h | h <;> [exact hc h.2; linarith [h.1]])
        exact r.2.1
    · by_cases hh : h0 < -1
      · -- the first tier is below -1: only the second one explains it, and it is positive
        have w' := w1a (by linarith)
        by_cases hc : ω * -a ≤ h1
        · have p : 0 < l1 := by nlinarith
          rcases anchor with h | h | h | h <;> linarith [h.1, h.2]
        · have r := cl True False True (fun p _ => by linarith) (fun _ _ => trivial) (fun _ p _ => by linarith) (fun _ _ _ => trivial) (fun h => h.elim) (fun _ _ => trivial) (fun h => h.elim)
            (fun _ h => by rcases h with h | h <;> [linarith [h.1]; exact hc (by linarith [h.2])])
          exact r.2.1
      · push Not at hh
        -- a > -(N + 1), so that nothing explains P
        have a1 : -(N + 1) ≤ a := by
          rcases le_or_gt 0 K with k0 | k0
          · rcases hK.eq_or_lt with k1 | k1
            · have e := g1 k1.ge; linarith
            · have := w k1; nlinarith
          · have s : ω * -K ≤ h0 := by rcases sK with h | h <;> linarith [h.1, h.2]
            have := w (by linarith); nlinarith
        have a2 : -ω < l0 := by nlinarith
        have l1' := low.resolve_left (by linarith)
        have h1n : h1 < 0 := by
          by_contra hc; push Not at hc
          rcases ha.eq_or_lt with h | h
          · have := w1c h; nlinarith
          · have := w1a h; nlinarith
        -- the second tier is negative and needs a > 0, but then it is not so low
        have hE : Er l1 h1 a := by
          by_contra hE
          exact (cl False True False (fun _ _ => trivial) (fun _ q => absurd q (not_le.2 h1n)) (fun h => h.elim) (fun h => h.elim) (fun _ q => by linarith) (fun h => h.elim) (fun _ h => hE h) (fun h => h.elim)).1
        have a0 : 0 < a ∧ -h1 ≤ a := by rcases hE with h | h <;> [exact h.2; linarith [h.1]]
        rcases ha.eq_or_lt with h | h
        · have := w1c h; nlinarith
        · have := w1a h; nlinarith

include hn in
/-- with P = 1 there are no such numbers -/
theorem fwd_one {W : ℝ} (hω : (n 1 : ℝ) * (n 0 + 2) ≤ W + 1) (v : Enz 2 (fun _ => False) True → ℝ) (lo hi c : ℕ → ℝ) (H : PTest 2 n (extS 2 (fun _ => True) (fun _ => False) True) W v lo hi c)
    (g1 : v (.inl ()) ≤ v (.inr (.inr ⟨(), trivial⟩)) → c 0 = hi 0) (g2 : v (.inr (.inr ⟨(), trivial⟩)) ≤ v (.inl ()) → c 0 = lo 0) (h1 : v (.inl ()) = 1) : False := by
  have hN : ∀ t, (1 : ℝ) ≤ n t := fun t => by exact_mod_cast hn t
  have F := facts n 2 (fun _ => True) (fun _ => False) True W two_pos (.inl trivial) False v lo hi c H
  have ek : k0 2 (fun _ => False) True v = v (.inr (.inr ⟨(), trivial⟩)) := dite_eq_left trivial
  rw [h1] at F g1 g2; rw [ek] at F
  have m1 := F.mem 1 (by omega)
  refine fwd_core (n 0) (n 1) (W + 1) (v (.inr (.inr ⟨(), trivial⟩))) (lo 0) (hi 0) (c 0) (lo 1) (hi 1) (hN 0) (hN 1) hω (F.mem 0 (by omega)) (m1.1.trans m1.2) (fun u w a b d => F.w0 u w a b False.elim (fun _ => d))
    (fun u w a b d => F.w 0 (by omega) u w a b False.elim (fun _ => d)) g1 g2 F.hy (fun cP c0 c1 a1 a2 a3 a4 a5 a6 a7 a8 => ?_)
  have r := F.cl cP (fun t => if t = 0 then c0 else c1) ⟨False.elim, fun t ht p q => ?_, fun t ht _ hc h => ?_, fun t ht _ hc h => ?_, fun t ht hc h => ?_, fun t ht hc h => ?_⟩
  · have r0 := r.2 0 (by omega); have r1 := r.2 1 (by omega); simp at r0 r1; exact ⟨r.1, r0, r1⟩
  · interval_cases t
    · simpa using a1 p q
    · simpa using a2 p q
  · rcases h with ⟨p, _, q⟩ | ⟨_, p, _⟩
    · interval_cases t
      · simpa using a3 hc p q
      · simpa using a4 hc p q
    · linarith
  · rcases h with ⟨_, p⟩ | ⟨p, _⟩
    · rw [mul_one] at p
      interval_cases t
      · exact a5 (by simpa using hc) p
      · exact a6 (by simpa using hc) p
    · linarith
  · obtain rfl : t = 0 := by omega
    simpa using a7 (by simpa using hc) h
  · obtain rfl : t = 0 := by omega
    simpa using a8 (by simpa using hc) h

include hn in
/-- the numbers of the test for forward fluxes are 0 -/
theorem fwd_zero {W : ℝ} (hω : (n 1 : ℝ) * (n 0 + 2) ≤ W + 1) (v : Enz 2 (fun _ => False) True → ℝ) (lo hi c : ℕ → ℝ) (H : PTest 2 n (extS 2 (fun _ => True) (fun _ => False) True) W v lo hi c)
    (g1 : v (.inl ()) ≤ v (.inr (.inr ⟨(), trivial⟩)) → c 0 = hi 0) (g2 : v (.inr (.inr ⟨(), trivial⟩)) ≤ v (.inl ()) → c 0 = lo 0) : (∀ e, v e = 0) ∧ ∀ t < 2, lo t = 0 ∧ hi t = 0 := by
  have hN : ∀ t, (1 : ℝ) ≤ n t := fun t => by exact_mod_cast hn t
  refine shared_zero n 2 (fun _ => True) (fun _ => False) True W hn two_pos (.inl trivial) (fun t ht => ?_) v lo hi c H ?_
  · have := hN 0; have := hN 1
    interval_cases t <;> nlinarith
  rcases lt_trichotomy (v (.inl ())) 0 with h | h | h
  · have q : 0 < (-v (.inl ()))⁻¹ := inv_pos.2 (by linarith)
    refine (fwd_one n hn hω _ _ _ _ (H.neg.scale _ q) (fun h' => ?_) (fun h' => ?_) (by simp only; exact inv_mul_cancel₀ (by linarith))).elim
    · have := (mul_le_mul_iff_right₀ q).1 h'; rw [g2 (by linarith)]
    · have := (mul_le_mul_iff_right₀ q).1 h'; rw [g1 (by linarith)]
  · exact h
  · have q : 0 < (v (.inl ()))⁻¹ := inv_pos.2 h
    refine (fwd_one n hn hω _ _ _ _ (H.scale _ q) (fun h' => ?_) (fun h' => ?_) (by simp only; exact inv_mul_cancel₀ h.ne')).elim
    · rw [g1 ((mul_le_mul_iff_right₀ q).1 h')]
    · rw [g2 ((mul_le_mul_iff_right₀ q).1 h')]

/-- **the safe side for forward fluxes** -/
theorem fwd_safe (k) (x) (hst : (net20 2 two_pos n hn).net.PosSteadyState k x) (hl : (net20 2 two_pos n hn).LoadLE x (1 / ((n 1 : ℝ) * (n 0 + 2) - 1))) (hf : (net20 2 two_pos n hn).NonnegFlux (kin2 n hn) k x) :
    StableSign ((net20 2 two_pos n hn).net.jac k x) (net20 2 two_pos n hn).net.rank := by
  have hN : ∀ t, (1 : ℝ) ≤ n t := fun t => by exact_mod_cast hn t
  have h0 := hN 0; have h1 := hN 1
  refine safe_class (fun w => ∀ c : (net20 2 two_pos n hn).Cpx, (net20 2 two_pos n hn).enz c = kin2 n hn c.1 → w (c, 1) ≤ w (c, 0)) (fun w _ _ hw t t0 t1 c hc => ?_) _ (by nlinarith) (fun w z q lo hi hw T h1 h2 h3 => ?_) k x hst hl hf
  · have := hw c hc
    show (w (c, 1) + w (c, 0)) / 2 + t * ((w (c, 1) - w (c, 0)) / 2) ≤ (w (c, 0) + w (c, 1)) / 2 + t * ((w (c, 0) - w (c, 1)) / 2)
    nlinarith [mul_nonneg t0 (sub_nonneg.2 this)]
  · -- the forms of the first tier are ordered
    have mK : ∀ i, kin2 n hn 0 ∈ (net20 2 two_pos n hn).act 0 i := fun i => by rw [act2]; simp
    have mF : ∀ i, pho2 n hn 0 ∈ (net20 2 two_pos n hn).act 0 i := fun i => by rw [act2]; simp
    have st : ∀ i, ∃ c : ℝ, 0 ≤ c ∧ z (.inr ⟨0, Fin.succ i⟩) - z (.inr ⟨0, Fin.castSucc i⟩) = c * (z (kin2 n hn 0) - z (pho2 n hn 0)) := fun i => by
      obtain ⟨J, a, b, p1, p2, _, _, e1, _, _, _, _, e2⟩ := step_two T (act2 n hn 0 i) (mK i) (mF i) (ne2 n hn 0)
      have : 0 ≤ J := by rw [e1]; exact sub_nonneg.2 (hw _ rfl)
      exact ⟨_, by positivity, e2⟩
    have inc : z (pho2 n hn 0) ≤ z (kin2 n hn 0) → ∀ k, z (.inr ⟨0, k⟩) ≤ z (.inr ⟨0, Fin.last _⟩) := fun h => by
      have : Monotone (fun k => z (.inr ⟨0, k⟩)) := Fin.monotone_iff_le_succ.2 (fun i => by obtain ⟨c, c0, e⟩ := st i; have := mul_nonneg c0 (sub_nonneg.2 h); linarith)
      exact fun k => this (Fin.le_last k)
    have dec : z (kin2 n hn 0) ≤ z (pho2 n hn 0) → ∀ k, z (.inr ⟨0, Fin.last _⟩) ≤ z (.inr ⟨0, k⟩) := fun h => by
      have : Antitone (fun k => z (.inr ⟨0, k⟩)) := Fin.antitone_iff_succ_le.2 (fun i => by obtain ⟨c, c0, e⟩ := st i; have := mul_nonneg c0 (sub_nonneg.2 h); linarith)
      exact fun k => this (Fin.le_last k)
    intro f
    refine path_num (path_in (T := 2)) _ z lo hi (fun t _ => T.kin t) (fun t _ => ⟨h1 t, h2 t⟩) (fun C H f _ => closedOn_all _ z lo hi (fun C hC => h3 C (T.closed h1 hC)) C (by rw [image_id] at H; exact H) f) (fun lo' hi' a' e hd hc => ?_) f (by rw [image_id]; exact on_all f)
    obtain ⟨e1, e2, e3⟩ := e 0 two_pos
    obtain ⟨k1, k2, e4, e5⟩ := h2 0
    refine fwd_zero n hn (by linarith) _ lo' hi' a' ⟨hd, hc⟩ (fun h => ?_) (fun h => ?_)
    · rw [e2, e3]; exact le_antisymm (h1 0 _).2 (e5.le.trans (inc h k2))
    · rw [e1, e3]; exact le_antisymm ((dec h k1).trans e4.ge) (h1 0 _).1

/-- **the unsafe side for forward fluxes** -/
theorem fwd_unsafe (lam : ℝ) (hlam : 1 / ((n 1 : ℝ) * (n 0 + 2) - 1) < lam) : ∃ k x, (net20 2 two_pos n hn).net.PosSteadyState k x ∧ (net20 2 two_pos n hn).PosFlux (kin2 n hn) k x ∧ (net20 2 two_pos n hn).LoadLE x lam ∧
    ∃ μ : ℝ, 0 < μ ∧ ∃ v : (net20 2 two_pos n hn).Sp → ℝ, v ≠ 0 ∧ ((net20 2 two_pos n hn).net.jac k x).mulVec v = μ • v := by
  have hN : ∀ t, (1 : ℝ) ≤ n t := fun t => by exact_mod_cast hn t
  have h0 := hN 0; have h1 := hN 1
  have ha : 0 < (n 1 : ℝ) * (n 0 + 2) - 1 := by nlinarith
  have hl : 0 < lam := (one_div_pos.2 ha).trans hlam
  obtain ⟨W, w1, w2⟩ := exists_between ((one_div_lt ha hl).1 hlam)
  have hW : 0 < W := (one_div_pos.2 hl).trans w1
  -- the small parameter
  obtain ⟨N, eN⟩ : ∃ N : ℝ, N = n 0 := ⟨_, rfl⟩
  obtain ⟨M, eM⟩ : ∃ M : ℝ, M = n 1 := ⟨_, rfl⟩
  rw [← eN] at h0 w2; rw [← eM] at h1 w2
  obtain ⟨δ, d0, d1, d2, d3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ δ * (M * (1 + 2 * N) + 2) < M * (N + 2) - (W + 1) ∧ δ * (1 + 2 * N + (W + 1)) < N + 1 := by
    have p1 : 0 < M * (1 + 2 * N) + 2 := by positivity
    have p2 : 0 < 1 + 2 * N + (W + 1) := by linarith
    obtain ⟨δ, a, b⟩ := exists_between (show 0 < min (1 / 2) (min ((M * (N + 2) - (W + 1)) / (M * (1 + 2 * N) + 2)) ((N + 1) / (1 + 2 * N + (W + 1)))) from
      lt_min (by norm_num) (lt_min (div_pos (by linarith) p1) (div_pos (by linarith) p2)))
    exact ⟨δ, a, b.trans_le (min_le_left _ _), (lt_div_iff₀ p1).1 (b.trans_le ((min_le_right _ _).trans (min_le_left _ _))), (lt_div_iff₀ p2).1 (b.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨a, ea⟩ : ∃ a, a = -1 + δ - N * (1 - 2 * δ) := ⟨_, rfl⟩
  have a1 : a < 0 := by rw [ea]; nlinarith
  have ma : M * (1 - a) = M * (N + 2) - δ * (M * (1 + 2 * N)) := by rw [ea]; ring
  have mem := mem_shared 2 (fun _ => True) (fun _ => False) True
  refine Exists.elim (path_wit_full (path_in (T := 2) (n := n) (ext := extS 2 (fun _ => True) (fun _ => False) True) (hn := hn) (h0 := ⟨.inl (), (mem 0).1.2 trivial⟩)
      (hext := fun e => match e with
        | .inl _ => ⟨0, two_pos, (mem 0).1.2 trivial⟩
        | .inr (.inl s) => s.2.elim
        | .inr (.inr _) => ⟨0, two_pos, ((mem 0).2.2 _).2 rfl⟩)) two_pos W
    (fun e => match e with
      | .inl _ => 1
      | .inr (.inl s) => s.2.elim
      | .inr (.inr _) => δ) (fun t => if t = 0 then -1 + δ else δ) (fun t => if t = 0 then a else δ - (M * (1 - a) - δ)) (fun t e => t = 0 ∧ e = .inl ()) (fun _ => True) (fun t ht u w huw hE hU => ?_) (fun cE cT H => ?_)) (fun z h => ?_)
  · interval_cases t
    · have q1 := hE (.inl ()) ((mem 0).1.2 trivial); have q2 := hE (.inr (.inr ⟨(), trivial⟩)) (((mem 0).2.2 _).2 rfl)
      simp only at q1 q2
      refine width_of _ 1 δ u w _ (by linarith) q1 q2 ?_ ?_ <;> simp only [ite_true, ← eN] <;> rw [ea] <;> nlinarith
    · have q1 := hE (.inl ()) ((mem 1).1.2 trivial); have q2 := hU one_pos
      simp only [Nat.sub_self, ite_true] at q1 q2
      refine width_of _ 1 a u w _ (by linarith) q1 q2 ?_ ?_ <;> simp only [one_ne_zero, ite_false, ← eM] <;> nlinarith
  · have x0 : δ - (M * (1 - a) - δ) < -(W + 1) := by rw [ma]; nlinarith
    have T1 : cT 1 := H.m 1 (by omega) (by simp only [one_ne_zero, ite_false]; nlinarith)
    have P : cE (.inl ()) := H.s 1 (by omega) _ ((mem 1).1.2 trivial) (by simp) T1 (Or.inr (by simp only [one_ne_zero, ite_false]; linarith))
    have T0 : cT 0 := H.e 0 (by omega) _ ((mem 0).1.2 trivial) (by simp) P (Or.inl (by simp only [ite_true]; nlinarith))
    have K : cE (.inr (.inr ⟨(), trivial⟩)) := H.s 0 (by omega) _ (((mem 0).2.2 _).2 rfl) (by simp) T0 (Or.inr (by simp only [ite_true]; nlinarith))
    refine ⟨fun e => ?_, fun t ht => by interval_cases t <;> assumption⟩
    rcases e with e | e | e
    exacts [P, e.2.elim, K]
  · obtain ⟨d, H, zl, zv⟩ := h
    obtain ⟨hk, hf, h0'⟩ := H.whole (fun t => mem_image.2 ⟨t, mem_univ _, rfl⟩)
    have zP : ∀ t, z (pho2 n hn t) = 1 := fun _ => zv (.inl ())
    have zK : z (kin2 n hn 0) = δ := zv (.inr (.inr ⟨(), trivial⟩))
    have za : z (kin2 n hn 1) = a := by
      have := zl 0 (Fin.last _)
      refine this.trans ?_
      show (if (0 : ℕ) = 0 then -1 + δ else δ) + ((n 0 : ℕ) : ℝ) * (((if (0 : ℕ) = 0 then a else δ - (M * (1 - a) - δ)) - (if (0 : ℕ) = 0 then -1 + δ else δ)) / (n 0 : ℕ)) = a
      simp only [ite_true]; rw [← eN]; field_simp; ring
    have E := Theorem18 n hn
    refine Exists.elim (unsafe_dir (A := net20 2 two_pos n hn) (kin2 n hn) (pho2 n hn) (act2 n hn) (ne2 n hn) W hW z (fun t _ => if t = 0 then (1 - 2 * δ) / (1 - δ) else (M * (1 - a) - δ) / (M * (1 - a)))
      (fun t _ => ?_) (fun t i => ?_) d hf h0' _ E.1 E.2.1) (fun k h => ?_)
    · have q : 1 < M * (1 - a) := by rw [ma]; nlinarith
      split_ifs
      · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
      · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    · have q : 1 < M * (1 - a) := by rw [ma]; nlinarith
      have e1 := zl t i.succ; have e2 := zl t i.castSucc
      have e3 : z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩) = ((if t.1 = 0 then a else δ - (M * (1 - a) - δ)) - (if t.1 = 0 then -1 + δ else δ)) / (n t : ℕ) := by
        refine (congrArg₂ (· - ·) e1 e2).trans ?_
        simp only [Fin.val_succ, Fin.val_castSucc]; push_cast
        show _ + _ * (_ / ((n t : ℕ) : ℝ)) - (_ + _ * (_ / ((n t : ℕ) : ℝ))) = _
        ring
      refine e3.trans ?_
      by_cases t0 : t = 0
      · subst t0
        rw [zK, zP]
        simp only [Fin.val_zero, ite_true]; rw [← eN, ea]
        have : 1 - δ ≠ 0 := by linarith
        field_simp; ring
      · obtain rfl : t = 1 := by omega
        rw [za, zP]
        simp only [Fin.val_one, one_ne_zero, ite_false]; rw [← eM]
        have : M ≠ 0 := by linarith
        have : 1 - a ≠ 0 := by linarith
        field_simp; ring
    · obtain ⟨x, a1', a2', a3', a4', _⟩ := h
      obtain ⟨b1, b2⟩ := unstable_state (by rwa [div_lt_iff₀ hl] at w1) hl a2' a3'
      exact ⟨k, x, a1', a4', b1, b2⟩

end
end EL.Gen
