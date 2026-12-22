/-
  Phase 28: a list check in chunks (each chunk in its own theorem, so that the kernel caches stay small).
-/
import Mathlib

namespace EL.S91

theorem all_chunks {α : Type} (f : α → Bool) (n : Nat) :
    ∀ (k : Nat) (l : List α), (∀ i < k, ((l.drop (n * i)).take n).all f = true) → l.length ≤ n * k → l.all f = true
  | 0, l, _, hk => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | k + 1, l, h, hk => by
    rw [← List.take_append_drop n l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), all_chunks f n k (l.drop n) (fun i hi => ?_) (by simp; rw [Nat.mul_succ] at hk; omega)⟩
    have := h (i + 1) (by omega)
    rwa [List.drop_drop, show n + n * i = n * (i + 1) by ring]

end EL.S91
