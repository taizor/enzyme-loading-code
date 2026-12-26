-- Refutation: two tiers that drive each other are not a forest.
import EnzymeLoadingLean.Forest
open EL.Gen
def loop : Arch (Fin 2) (Fin 1) where
  n _ := 1
  hn _ := le_rfl
  act t _ := {.inl 0, .inr ⟨1 - t, 1⟩}
  hact _ _ := ⟨_, Finset.mem_insert_self _ _⟩
  hext e := ⟨0, ⟨0, one_pos⟩, by rw [Subsingleton.elim e 0]; exact Finset.mem_insert_self _ _⟩
theorem refute : ¬ loop.Forest := by
  intro h
  obtain ⟨t, _, ht⟩ := h.leaf Finset.univ ⟨0, Finset.mem_univ _⟩
  have h1 : loop.IsLink (⟨0, 1⟩, 1) := ⟨⟨0, one_pos⟩, by decide +kernel⟩
  have h2 : loop.IsLink (⟨1, 1⟩, 0) := ⟨⟨0, one_pos⟩, by decide +kernel⟩
  have e := ht _ _ h1 h2 (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) (by fin_cases t <;> simp) (by fin_cases t <;> simp)
  have := congrArg Prod.snd e
  simp at this
