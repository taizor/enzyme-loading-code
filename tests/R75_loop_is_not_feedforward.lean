-- Refutation: two tiers that drive each other are not feed-forward.
import EnzymeLoadingLean.Statement
open EL.Gen
def loop : Arch (Fin 2) (Fin 1) where
  n _ := 1
  hn _ := le_rfl
  act t _ := {.inl 0, .inr ⟨1 - t, 1⟩}
  hact _ _ := ⟨_, Finset.mem_insert_self _ _⟩
  hext e := ⟨0, ⟨0, one_pos⟩, by rw [Subsingleton.elim e 0]; exact Finset.mem_insert_self _ _⟩
theorem refute : ¬ loop.Feedforward := by
  rintro ⟨ρ, h⟩
  have h1 := h 0 1 1 ⟨⟨0, one_pos⟩, by decide +kernel⟩
  have h2 := h 1 1 0 ⟨⟨0, one_pos⟩, by decide +kernel⟩
  omega
