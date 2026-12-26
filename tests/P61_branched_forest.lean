-- Positive: Corollary 27 on a branched forest.  The single cycles 0 and 1 share the phosphatase 1; the top form of cycle 0 drives cycle 1 and also cycle 2, which has its own phosphatase 2.
-- The threshold is that of the pair: loading 1/2.
import EnzymeLoadingLean.Core
open EL.Gen Finset
def B : Arch (Fin 3) (Fin 3) where
  n _ := 1
  hn _ := le_rfl
  act t _ := if t = 0 then {.inl 0, .inl 1} else if t = 1 then {.inr ⟨0, Fin.last _⟩, .inl 1} else {.inr ⟨0, Fin.last _⟩, .inl 2}
  hact t _ := by split_ifs <;> exact ⟨_, mem_insert_self _ _⟩
  hext e := by fin_cases e <;> [exact ⟨0, 0, by simp⟩; exact ⟨0, 0, by simp⟩; exact ⟨2, 0, by simp⟩]
theorem a0 (i) : B.act 0 i = {.inl 0, .inl 1} := rfl
theorem a1 (i) : B.act 1 i = {.inr ⟨0, Fin.last _⟩, .inl 1} := rfl
theorem a2 (i) : B.act 2 i = {.inr ⟨0, Fin.last _⟩, .inl 2} := rfl
def β (t : Fin 3) : Fin 2 := if t = 2 then 1 else 0
theorem run : B.SharedRun 1 (fun t => if t = 0 then 0 else 1) (.inl 0) (.inl 1) where
  inj t ht t' ht' h := by interval_cases t <;> interval_cases t' <;> simp_all
  first i := rfl
  next t ht i := by obtain rfl : t = 0 := by omega
                    rfl
  laws := by simp [Arch.lw]
  out t ht := by simp [Arch.lw]
theorem link (l : B.Link) (h : B.IsLink l) : l.1 = ⟨0, Fin.last _⟩ := by
  obtain ⟨p, t⟩ := l
  obtain ⟨i, h⟩ := h
  have h : (Sum.inr p : B.Free) ∈ B.act t i := h
  fin_cases t
  · rw [show B.act _ i = _ from a0 i] at h; simp at h
  · rw [show B.act _ i = _ from a1 i] at h; simpa using h
  · rw [show B.act _ i = _ from a2 i] at h; simpa using h
theorem w : W20 (fun t => (B.n (if t = 0 then 0 else 1) : ℝ)) 1 = 2 := by
  rw [W20_one _ (fun _ => by exact_mod_cast B.hn _)]
  have : root ((1 - 1) * (1 + 2)) ((2 * 1 - 1) * (1 + 1)) ≤ 2 := root_le' _ _ _ (by norm_num) (by norm_num)
  show W18 ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) = 2
  rw [Nat.cast_one, W18, max_eq_left (by norm_num at this ⊢; exact this)]; norm_num
theorem positive : B.Exact 2 := by
  refine (Theorem12_forest β 2 two_pos (fun S hS => ?_) (fun e t t' i i' h h' => ?_) (fun t => ?_)).2 (fun C hC h => ?_) (.run 1 _ _ _ le_rfl run w)
  · obtain ⟨b, hb⟩ := hS
    have two : ∀ t : Fin 3, β 0 ≠ β t → β t = 1 := fun t h => by fin_cases t <;> simp_all [β]
    refine ⟨b, hb, fun l l' h1 h2 _ _ _ _ c c' _ _ => ?_⟩
    have e := link l h1; have e' := link l' h2
    refine ⟨e.trans e'.symm, ?_⟩
    rw [e] at c; rw [e'] at c'
    exact (two _ c).trans (two _ c').symm
  · fin_cases t <;> fin_cases t' <;> first | rfl | (exfalso; revert h h'; fin_cases e <;> decide +kernel +revert)
  · by_cases ht : t = 2
    · subst ht
      rw [show (univ.filter fun u => β u = β 2) = {2} by decide]
      exact .tier 2 (fun i k h => by rw [a2] at h; simp at h) (by show ((1 : ℕ) : ℝ) - 1 ≤ 2; norm_num)
    · rw [show (univ.filter fun u => β u = β t) = (range 2).image (fun t => if t = 0 then (0 : Fin 3) else 1) by revert ht; revert t; decide]
      exact .run 1 _ _ _ le_rfl run w.le
  · have c1 := h 0 ⟨0, one_pos⟩ (.inl 0) (by rw [a0]; simp); have c2 := h 0 ⟨0, one_pos⟩ (.inl 1) (by rw [a0]; simp)
    have c3 := h 1 ⟨0, one_pos⟩ (.inr ⟨0, Fin.last _⟩) (by rw [a1]; simp)
    have c4 := h 2 ⟨0, one_pos⟩ (.inr ⟨0, Fin.last _⟩) (by rw [a2]; simp); have c5 := h 2 ⟨0, one_pos⟩ (.inl 2) (by rw [a2]; simp)
    simp only [Arch.lw, Sum.map_inl, Sum.map_inr, id] at c1 c2 c3 c4 c5
    have all : ∀ l, C l ↔ C (.inr 0) := by
      rintro (e | t)
      · fin_cases e; exacts [c1.symm, c2.symm, c5.symm.trans c4]
      · fin_cases t; exacts [Iff.rfl, c3, c4]
    obtain ⟨l, hl⟩ := hC
    exact fun l' => (all l').2 ((all l).1 hl)
