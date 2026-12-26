/-
  **Applications**: Propositions 4, 11, 15-17, Theorem 14, Corollaries 26 and 27.
-/
import EnzymeLoadingLean.Corollaries
import EnzymeLoadingLean.Forest
import EnzymeLoadingLean.OneTier

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

/-- **Corollary 27 of the paper**, for a run of any length: one phosphatase on the tiers a .. a + L of a path -/
theorem Corollary27 (T a L : ℕ) (hL : 1 ≤ L) (h : a + L < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : (net27 T a L h n hn).Exact (W27 (fun t => (n t : ℝ)) T (by omega) a L) := by
  have hN : ∀ t, (1 : ℝ) ≤ n t := fun t => by exact_mod_cast hn t
  obtain ⟨p, b⟩ := W20_size (fun u => (n (a + u) : ℝ)) (fun _ => hN _) L hL
  have le := fun t (ht : t < T) => Finset.le_sup' (fun t => if a ≤ t ∧ t ≤ a + L then W20 (fun u => (n (a + u) : ℝ)) L else (n t : ℝ) - 1) (mem_range.2 ht)
  have run : W20 (fun u => (n (a + u) : ℝ)) L ≤ W27 (fun t => (n t : ℝ)) T (by omega) a L := by
    have := le a (by omega); simp only [le_refl, Nat.le_add_right, and_self, ite_true] at this; exact this
  have pW := p.trans_le run
  have size : ∀ t < T, (n t : ℝ) ≤ W27 (fun t => (n t : ℝ)) T (by omega) a L + 1 := fun t ht => by
    by_cases hc : a ≤ t ∧ t ≤ a + L
    · have := b (t - a) (by omega); rw [show a + (t - a) = t by omega] at this; linarith
    · have := le t ht; simp only [hc, ite_false] at this
      have : (n t : ℝ) - 1 ≤ W27 (fun t => (n t : ℝ)) T (by omega) a L := this
      linarith
  refine exact_of _ pW (shared_safe n _ _ _ _ _ hn _ _ _ (.inl trivial) pW size fun y e lo hi c F _ mix => ?_) (fun W hW hlt => ?_)
  · -- only the run remains
    have F1 := drop_lasts (S := fun t => a ≤ t ∧ t ≤ a + L) hN (a + L) (T - 1 - (a + L)) (fun t h1 h2 => size t (by omega)) (fun t h1 (h2 : a ≤ t ∧ t ≤ a + L) => by omega) (by rwa [show a + L + 1 + (T - 1 - (a + L)) = T by omega])
    obtain ⟨y', F2⟩ := drop_firsts L a hN (fun t ht => size t (by omega)) (fun t ht (h2 : a ≤ t ∧ t ≤ a + L) => by omega) F1
    refine nt20 (fun _ => hN _) L hL run (fun t ht => ⟨Nat.le_add_right _ _, by omega⟩) (fun t ht h2 => h2 ⟨Nat.le_add_right _ _, by omega⟩) F2 ?_
    -- it has a tier of both signs
    by_contra hc; push Not at hc
    exact (F2.cl False (fun _ => False) ⟨False.elim, fun t ht h1 h2 => absurd h2 (not_le.2 (hc t ht h1)), fun _ _ _ h _ => h, fun _ _ _ h _ => h, fun _ _ h _ => h, fun _ _ h _ => h⟩).1
  · have hω : 0 < W + 1 := by linarith
    obtain ⟨t, ht, h'⟩ := (Finset.lt_sup'_iff _).1 hlt
    have ht := mem_range.1 ht
    by_cases hc : a ≤ t ∧ t ≤ a + L
    · rw [ite_eq_left hc] at h'
      exact unsafe_shared T _ _ _ n hn _ _ _ (.inl trivial) W hW a (a + L) (by omega) h (cfg20 n hn a L hL True (fun u hu => ⟨Nat.le_add_right _ _, by omega⟩) (fun u hu h2 => h2 ⟨Nat.le_add_right _ _, by omega⟩) W hW h')
    · rw [ite_eq_right hc] at h'
      exact unsafe_shared T _ _ _ n hn _ _ _ (.inl trivial) W hW t t le_rfl ht (cfg_out hω t hc hc (fun h => absurd trivial h) (by linarith))

/-- two tiers of the run -/
theorem W27_two (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (T a : ℕ) (hT : 0 < T) (h : a + 1 < T) (w : ℝ) (h1 : W18 (n a) (n (a + 1)) = w) (h2 : ∀ t < T, ¬ (a ≤ t ∧ t ≤ a + 1) → (n t : ℝ) - 1 ≤ w) : W27 (fun t => (n t : ℝ)) T hT a 1 = w := by
  have e : W20 (fun u => (n (a + u) : ℝ)) 1 = w := (W20_one _ (fun u => by exact_mod_cast hn _)).trans h1
  unfold W27
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun t ht => ?_
    split_ifs with hc
    exacts [e.le, h2 t (mem_range.1 ht) hc]
  · have := Finset.le_sup' (fun t => if a ≤ t ∧ t ≤ a + 1 then W20 (fun u => (n (a + u) : ℝ)) 1 else (n t : ℝ) - 1) (mem_range.2 (by omega : a < T))
    simp only [le_refl, Nat.le_add_right, and_self, ite_true] at this
    exact e.ge.trans this

/-- a value of W18 from the largest root -/
theorem root_eq (B C w : ℝ) (h : 0 ≤ 2 * w - B) (e : w ^ 2 - B * w - C = 0) : root B C = w := by
  unfold root
  rw [show B ^ 2 + 4 * C = (2 * w - B) ^ 2 by linear_combination -4 * e, Real.sqrt_sq h]; ring

theorem root_le' (B C w : ℝ) (h : 0 ≤ 2 * w - B) (e : 0 ≤ w ^ 2 - B * w - C) : root B C ≤ w := by
  unfold root
  have : Real.sqrt (B ^ 2 + 4 * C) ≤ 2 * w - B := Real.sqrt_le_iff.2 ⟨h, by nlinarith⟩
  linarith

/-- **the values of Propositions 15, 16 and 17** -/
theorem table (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (a b : ℕ) (w : ℝ) (ha : n 0 = a) (hb : n 1 = b) (h1 : (b : ℝ) * (a + 2) - 1 ≤ w) (h2 : 0 ≤ 2 * w - ((a : ℝ) - 1) * (b + 2))
    (h3 : (w = (b : ℝ) * (a + 2) - 1 ∧ 0 ≤ w ^ 2 - ((a : ℝ) - 1) * (b + 2) * w - (2 * a - 1) * (b + 1)) ∨ w ^ 2 - ((a : ℝ) - 1) * (b + 2) * w - (2 * a - 1) * (b + 1) = 0) :
    (net20 2 two_pos n hn).Exact w := by
  have e : W18 (n 0) (n 1) = w := by
    rw [ha, hb]; unfold W18
    rcases h3 with ⟨e, h⟩ | h
    · rw [← e]; exact max_eq_left (root_le' _ _ _ h2 h)
    · rw [root_eq _ _ _ h2 h]; exact max_eq_right h1
  rw [← e]; exact Theorem18 n hn

theorem Proposition17 : EL.Statement.P17 := by
  intro n hn p hp h0 h1
  have sq : ∀ m : ℝ, 0 ≤ m → √m ^ 2 = m ∧ 0 ≤ √m := fun m hm => ⟨Real.sq_sqrt hm, Real.sqrt_nonneg m⟩
  have lb : ∀ (m c : ℝ), 0 ≤ c → c ^ 2 ≤ m → c ≤ √m := fun m c hc h => Real.le_sqrt_of_sq_le h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine table n hn _ _ _ h0 h1 ?_ ?_ ?_ <;> push_cast
  any_goals norm_num
  all_goals
    have a1 := sq 33 (by norm_num); have a2 := sq 19 (by norm_num); have a3 := sq 31 (by norm_num); have a4 := sq 137 (by norm_num); have a5 := sq 57 (by norm_num); have a6 := sq 54 (by norm_num); have a7 := sq 91 (by norm_num)
    have b1 := lb 33 3 (by norm_num) (by norm_num); have b2 := lb 19 1 (by norm_num) (by norm_num); have b3 := lb 31 5 (by norm_num) (by norm_num); have b4 := lb 137 1 (by norm_num) (by norm_num)
    have b5 := lb 57 5 (by norm_num) (by norm_num); have b7 := lb 91 5 (by norm_num) (by norm_num)
    first | linarith | (right; linarith [a1.1, a2.1, a3.1, a4.1, a5.1, a6.1, a7.1]) | linarith [a6.1]

/-- **Proposition 4 of the paper**, the exact part -/
theorem Proposition4 : EL.Statement.P4 := fun n hn => ⟨fun h => by have := Theorem5 n hn (by omega); rw [h] at this; norm_num at this; exact this,
  fun h => by have := Theorem5 n hn (by omega); rw [h] at this; norm_num at this; exact this⟩

/-- **Theorem 18 of the paper, the crossover** -/
theorem Crossover : EL.Statement.T18X := by
  intro n m hn hm
  have h0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have p := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
  constructor
  · intro h
    by_contra hc
    have hc : (2 * n + 1 : ℝ) ≤ 3 * m := by exact_mod_cast (by omega : 2 * n + 1 ≤ 3 * m)
    refine absurd (root_le' _ _ ((m : ℝ) * (n + 2) - 1) (by nlinarith) ?_) (not_le.2 h)
    nlinarith [mul_nonneg (by nlinarith : 0 ≤ (m : ℝ) * (n + 2) - 1) (by linarith : (0 : ℝ) ≤ 3 * m - 1 - 2 * n)]
  · intro h
    have h : (3 * m : ℝ) ≤ 2 * n := by exact_mod_cast h
    by_contra hc
    have g := root_ge (((n : ℝ) - 1) * (m + 2)) ((2 * (n : ℝ) - 1) * (m + 1)) ((m : ℝ) * (n + 2) - 1) (mul_nonneg (by linarith) (by linarith)) (not_lt.1 hc)
    nlinarith [mul_nonneg (by nlinarith : 0 ≤ (m : ℝ) * (n + 2) - 1) (by linarith : (0 : ℝ) ≤ 2 * n - 3 * m)]

/-- **Theorem 14 of the paper** -/
theorem Theorem14 : EL.Statement.T14 := by
  intro n hn lam hlam
  have h0 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
  have h1 : (1 : ℝ) ≤ n 1 := by exact_mod_cast hn 1
  have pos : ∀ B C : ℝ, 0 ≤ B → 0 < C → 0 < root B C := fun B C hB hC => by
    unfold root; have := Real.sqrt_pos.2 (by positivity : 0 < B ^ 2 + 4 * C); linarith
  have p := pos (3 * ((n 0 : ℝ) - 1)) (2 * (2 * n 0 - 1)) (by linarith) (by linarith)
  have p' := pos (((n 0 : ℝ) - 1) * (n 1 + 2)) ((2 * n 0 - 1) * (n 1 + 1)) (mul_nonneg (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  have le : Wrev (n 0) ≤ W18 (n 0) (n 1) := by
    refine le_max_of_le_right ?_
    have g := root_ge (((n 0 : ℝ) - 1) * (n 1 + 2)) ((2 * n 0 - 1) * (n 1 + 1)) _ (mul_nonneg (by linarith) (by linarith)) le_rfl
    have b : ((n 0 : ℝ) - 1) * (n 1 + 2) ≤ 2 * root (((n 0 : ℝ) - 1) * (n 1 + 2)) ((2 * n 0 - 1) * (n 1 + 1)) := by
      unfold root; linarith [Real.sqrt_nonneg ((((n 0 : ℝ) - 1) * (n 1 + 2)) ^ 2 + 4 * ((2 * n 0 - 1) * (n 1 + 1)))]
    generalize root (((n 0 : ℝ) - 1) * (n 1 + 2)) ((2 * n 0 - 1) * (n 1 + 1)) = w at *
    have q := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
    exact root_le' _ _ _ (by nlinarith) (by nlinarith [mul_nonneg q p'.le])
  obtain ⟨k, x, a, b, c⟩ := (Theorem18 n hn).2.2 lam ((one_div_le_one_div_of_le p le).trans_lt hlam)
  exact ⟨k, x, a, trivial, b, c⟩

/-- **Corollary 26 of the paper** -/
theorem Corollary26 : EL.Statement.C26 := by
  intro n hn h0 h1 h2
  have v1 : W18 2 2 = 7 := by unfold W18; rw [max_eq_left (root_le' _ _ _ (by norm_num) (by norm_num))]; norm_num
  have v2 : W18 1 2 = 5 := by unfold W18; rw [max_eq_left (root_le' _ _ _ (by norm_num) (by norm_num))]; norm_num
  constructor
  · have := Corollary27 3 1 1 le_rfl (by norm_num) n hn
    rwa [W27_two n hn 3 1 _ (by norm_num) 7 (by simpa [h1, h2] using v1) (fun t ht hc => by obtain rfl : t = 0 := by omega
                                                                                            rw [h0]; norm_num)] at this
  · have := Corollary27 3 0 1 le_rfl (by norm_num) n hn
    rwa [W27_two n hn 3 0 _ (by norm_num) 5 (by simpa [h0, h1] using v2) (fun t ht hc => by obtain rfl : t = 2 := by omega
                                                                                            rw [h2]; norm_num)] at this

/-! ### Proposition 11 -/

theorem on_one {τ ε : Type} [DecidableEq τ] [DecidableEq ε] {A : Arch τ ε} (t : τ) (f : A.Free) : A.On {t} f ↔ (∃ k, f = .inr ⟨t, k⟩) ∨ ∃ i, f ∈ A.act t i := by
  simp [Arch.On]

/-- **Proposition 11 of the paper**, for cycles of any size -/
theorem Proposition11 : EL.Statement.P11 := by
  intro n hn
  refine ⟨fun W hW h0 h1 => ?_, ?_⟩
  · have a0 : ∀ i, (netPar n hn).act 0 i = {.inl 0, .inl 2} := fun _ => rfl
    have a1 : ∀ i, (netPar n hn).act 1 i = {.inl 1, .inl 2} := fun _ => rfl
    refine (Theorem12_modules W hW ?_).1
    rw [show (univ : Finset (Fin 2)) = {0} ∪ {1} by decide]
    refine .join (f := .inl 2) (.module (.tier 0 (fun i k h => by rw [a0] at h; simp at h) h0)) (.module (.tier 1 (fun i k h => by rw [a1] at h; simp at h) h1)) (by decide) ⟨?_, fun g h h' => ?_, fun t ht k h => ?_⟩
    · exact (on_one _ _).2 (Or.inr ⟨⟨0, hn 0⟩, by rw [a0]; simp⟩)
    · rcases (on_one _ _).1 h with ⟨k, rfl⟩ | ⟨i, h⟩ <;> rcases (on_one _ _).1 h' with ⟨k', h'⟩ | ⟨i', h'⟩
      · simp at h'
      · rw [a1] at h'; simp at h'
      · subst h'; rw [a0] at h; simp at h
      · rw [a0] at h; rw [a1] at h'
        simp only [mem_insert, mem_singleton] at h h'
        rcases h with rfl | h
        · simp at h'
        · exact h
    · obtain rfl := mem_singleton.1 ht
      rcases (on_one _ _).1 h with ⟨k', h⟩ | ⟨i, h⟩
      · simp at h
      · rw [a0] at h; simp at h
  · have a0 : ∀ i, (netSib n hn).act 0 i = {.inl 0, .inl 1} := fun _ => rfl
    have a1 : ∀ i, (netSib n hn).act 1 i = {.inr ⟨0, Fin.last _⟩, .inl 2} := fun _ => rfl
    have a2 : ∀ i, (netSib n hn).act 2 i = {.inr ⟨0, Fin.last _⟩, .inl 2} := fun _ => rfl
    have p1 : (1 : ℝ) ≤ n 1 := by exact_mod_cast hn 1
    have p2 : (1 : ℝ) ≤ n 2 := by exact_mod_cast hn 2
    have hW : 0 < max ((n 0 : ℝ) - 1) (n 1 + n 2 - 1) := lt_max_of_lt_right (by linarith)
    have tw : (netSib n hn).Twins 1 2 (.inr ⟨0, Fin.last _⟩) (.inl 2) := ⟨by decide, a1, a2, by simp [Arch.lw], by simp [Arch.lw]⟩
    have on0 : ∀ g, (netSib n hn).On {0} g → (∃ k, g = .inr ⟨0, k⟩) ∨ g = .inl 0 ∨ g = .inl 1 := fun g h => by
      rcases (on_one _ _).1 h with h | ⟨i, h⟩
      · exact Or.inl h
      · rw [a0] at h; simpa using Or.inr h
    have on12 : ∀ g, (netSib n hn).On {1, 2} g → (∃ k, g = .inr ⟨1, k⟩) ∨ (∃ k, g = .inr ⟨2, k⟩) ∨ g = .inr ⟨0, Fin.last _⟩ ∨ g = .inl 2 := fun g h => by
      rw [show ({1, 2} : Finset (Fin 3)) = {1} ∪ {2} from rfl, on_union, on_one, on_one] at h
      rcases h with (h | ⟨i, h⟩) | (h | ⟨i, h⟩)
      · exact Or.inl h
      · rw [a1, mem_insert, mem_singleton] at h; exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · rw [a2, mem_insert, mem_singleton] at h; exact Or.inr (Or.inr h)
    refine (Theorem12_modules _ hW ?_).2 (fun C hC hcl => ?_) ?_
    · rw [show (univ : Finset (Fin 3)) = {0} ∪ {1, 2} by decide]
      refine .join (f := .inr ⟨0, Fin.last _⟩) (.module (.tier 0 (fun i k h => by rw [a0] at h; simp at h) (le_max_left _ _))) (.module (.twins 1 2 _ _ tw (le_max_right _ _))) (by decide) ⟨?_, fun g h h' => ?_, fun t ht k h => ?_⟩
      · exact (on_one _ _).2 (Or.inl ⟨_, rfl⟩)
      · rcases on0 g h with ⟨k, rfl⟩ | rfl | rfl <;> rcases on12 _ h' with ⟨k', h'⟩ | ⟨k', h'⟩ | h' | h' <;> first | exact h' | simp at h'
      · rcases on0 _ h with ⟨k', h⟩ | h | h
        · cases h; simp at ht
        · simp at h
        · simp at h
    · -- connected: tier 0 with 0, 1; the top form of tier 0 with 1 and 2; these with 2
      have c1 := hcl 0 ⟨0, hn 0⟩ (.inl 0) (by rw [a0]; simp); have c2 := hcl 0 ⟨0, hn 0⟩ (.inl 1) (by rw [a0]; simp)
      have c3 := hcl 1 ⟨0, hn 1⟩ (.inr ⟨0, Fin.last _⟩) (by rw [a1]; simp); have c4 := hcl 1 ⟨0, hn 1⟩ (.inl 2) (by rw [a1]; simp)
      have c5 := hcl 2 ⟨0, hn 2⟩ (.inr ⟨0, Fin.last _⟩) (by rw [a2]; simp)
      simp only [Arch.lw, Sum.map_inl, Sum.map_inr, id] at c1 c2 c3 c4 c5
      have all : ∀ l, C l ↔ C (.inr 0) := by
        rintro (e | t)
        · fin_cases e; exacts [c1.symm, c2.symm, c4.symm.trans c3]
        · fin_cases t; exacts [Iff.rfl, c3, c5]
      obtain ⟨l, hl⟩ := hC
      exact fun l' => (all l').2 ((all l).1 hl)
    · rcases le_total ((n 1 : ℝ) + n 2 - 1) (n 0 - 1) with h | h
      · exact .tier 0 (.inl 0) (.inl 1) a0 (by simp [Arch.lw]) (by simp [Arch.lw]) (by simp [Arch.lw]) (max_eq_left h).symm
      · exact .twins 1 2 _ _ tw (max_eq_right h).symm
end EL.Gen
