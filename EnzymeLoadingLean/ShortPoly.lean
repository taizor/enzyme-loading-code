/-
  Phase 23: substitution into polynomials (for the short paths of Proposition S150).

  `psub imgs p` replaces variable i of p by the polynomial `imgs[i]` (by 1 beyond the list); `psub_eval`: its value is p at the values of the
  images.  The entries of a letter on tier t are polynomials in (n, W) (variables 0, 1); the short-path checks substitute
  n = 1 + a_t and W = B + w, with B a lower bound of the threshold, in the variables a_0, a_1, …, w.
-/
import EnzymeLoadingLean.ShortBase

namespace EL.Short
open EL EL.S88 EL.Deriv EL.Cone

def monoSub (imgs : List Poly) : Nat → Mono → Poly
  | _, [] => [(1, [])]
  | i, k :: e => Poly.mul (powP (imgs.getD i [(1, [])]) k) (monoSub imgs (i + 1) e)

def psub (imgs : List Poly) (p : Poly) : Poly :=
  p.foldr (fun t acc => merge (mulTerm t.1 [] (monoSub imgs 0 t.2)) acc) []

theorem monoEval_cons (x : Nat → ℝ) (k : Nat) (e : Mono) :
    monoEval x (k :: e) = x 0 ^ k * monoEval (fun i => x (i + 1)) e := by
  simp [monoEval]

theorem monoSub_eval (x : Nat → ℝ) (imgs : List Poly) : ∀ (i : Nat) (e : Mono),
    Poly.eval x (monoSub imgs i e) = monoEval (fun j => Poly.eval x (imgs.getD (i + j) [(1, [])])) e
  | _, [] => by simp [monoSub, Poly.eval, monoEval]
  | i, k :: e => by
    rw [monoSub, Poly.eval_mul, eval_powP, monoSub_eval x imgs (i + 1) e, monoEval_cons]
    simp only [Nat.add_zero]
    congr 2; funext j; congr 2; omega

theorem psub_eval (x : Nat → ℝ) (imgs : List Poly) (p : Poly) :
    Poly.eval x (psub imgs p) = Poly.eval (fun j => Poly.eval x (imgs.getD j [(1, [])])) p := by
  induction p with
  | nil => simp [psub, Poly.eval]
  | cons t p ih =>
    simp only [psub, List.foldr_cons] at ih ⊢
    rw [Poly.eval_merge, Poly.eval_mulTerm, ih, monoSub_eval]
    simp [Poly.eval, monoEval]

end EL.Short
