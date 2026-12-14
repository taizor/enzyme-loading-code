-- Refutation (Phase 06): the domain W ≥ 2n - 1 is needed: the certificate of first-032 has a negative coefficient at
-- n = 1, W = -1 (num · den = -1 < 0 there), so the cone inclusion fails outside the domain.
import EnzymeLoadingLean.ConeCertAll
import EnzymeLoadingLean.ConeCert
open EL EL.S88 EL.Cone EL.ConeData EL.Deriv
def evalZ (p : Poly) (n W : Int) : Int := (p.map (fun t => t.1 * n ^ (t.2.getD 0 0) * W ^ (t.2.getD 1 0))).sum
theorem evalZ_eq (p : Poly) (n W : Int) : Poly.eval (xs n W) p = (evalZ p n W : ℝ) := by
  induction p with
  | nil => simp [evalZ, Poly.eval]
  | cons t p ih =>
    simp only [Poly.eval, evalZ, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Cone.monoEval_xs]; push_cast; ring
def c32 : CertData := (firstCerts.find? (fun c => c.letter == 32)).getD ⟨0, 0, [], [], []⟩
theorem key : (c32.nums.map decodeP).any (fun p => decide (evalZ p 1 (-1) * evalZ (decodeP c32.den) 1 (-1) < 0)) = true := by
  decide +kernel
theorem refute : ¬ ∀ n W : ℝ, 1 ≤ n → ∀ p ∈ c32.nums.map decodeP,
    0 ≤ Poly.eval (xs n W) p / Poly.eval (xs n W) (decodeP c32.den) := by
  intro h
  obtain ⟨p, hp, hneg⟩ := List.any_eq_true.1 key
  have := h 1 (-1) le_rfl p hp
  have e1 := evalZ_eq p 1 (-1); have e2 := evalZ_eq (decodeP c32.den) 1 (-1)
  push_cast at e1 e2; rw [e1, e2] at this
  simp only [decide_eq_true_eq] at hneg
  have hneg' : ((evalZ p 1 (-1) : ℝ) * (evalZ (decodeP c32.den) 1 (-1) : ℝ)) < 0 := by exact_mod_cast hneg
  rcases lt_trichotomy (evalZ (decodeP c32.den) 1 (-1) : ℝ) 0 with hd | hd | hd
  · have := div_nonneg_iff.1 this
    rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith
  · rw [hd] at hneg'; simp at hneg'
  · have := div_nonneg_iff.1 this
    rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith
