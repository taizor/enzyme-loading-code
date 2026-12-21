/-
  Phase 24: the open start rows reduce to 18 + 42 extreme rows.

  An open-start piece begins with a middle letter read from the level-0 state.  Its row is a nonnegative
  combination of the extreme rows (certificates `rowCerts`, checked against the stored letters with `certOK`; signs on
  n ≥ 1, W ≥ 2n − 1), and the value of a word is linear in the row, so a word whose first row is not extreme is a
  nonnegative combination of words with extreme first rows (`row_comb_nonneg`).
-/
import EnzymeLoadingLean.Short3C
import EnzymeLoadingLean.ShortRowData

namespace EL.Short
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen EL.S58 EL.Kron

def rowZ (L : Ent) : Ent := L.filter (fun e => e.1 == 0)

theorem entryP_rowZ (L : Ent) (y : Nat) : entryP (rowZ L) 0 y = entryP L 0 y := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    unfold rowZ at ih ⊢
    rw [List.filter_cons]
    by_cases h : e.1 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte, entryP, List.foldr_cons]
      unfold entryP at ih; rw [ih]
    · simp only [show (e.1 == 0) = false from by simpa using h, Bool.false_eq_true, ↓reduceIte]
      rw [ih]; unfold entryP; simp only [List.foldr_cons]
      simp [h]

theorem mat_rowZ (L : Ent) (n W : ℝ) (k : Fin 20) : mat (rowZ L) n W 0 k = mat L n W 0 k := by
  simp [mat, ev, entryP_rowZ]

def rowExt (l : Nat) : List Nat := if l = 1 then rowExt1 else rowExt2

/-- a certificate: its letter has level l, the support is extreme, and certOK holds for the level-0 rows -/
def rowCertOK (c : Nat × Nat × List Nat × List Nat × List (List Nat)) : Bool :=
  c.2.2.1.all (fun g => (rowExt c.1).contains g) &&
  certOK (rowZ (letterOf 1 c.2.1)) (c.2.2.1.map (fun g => rowZ (letterOf 1 g))) (decodeP c.2.2.2.1)
    (c.2.2.2.2.map decodeP)

theorem sum_zip_mul (nums : List Poly) (Gs : List Ent) (a : Poly → ℝ) (b : Ent → Fin 20 → ℝ) (r : Fin 20 → ℝ) :
    ∑ k : Fin 20, (List.zipWith (fun p G => a p * b G k) nums Gs).sum * r k =
      (List.zipWith (fun p G => a p * ∑ k : Fin 20, b G k * r k) nums Gs).sum := by
  induction nums generalizing Gs with
  | nil => simp
  | cons p nums ih =>
    cases Gs with
    | nil => simp
    | cons G Gs =>
      simp only [List.zipWith_cons_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl (fun k _ => by ring)

/-- **a word with a certified first row** is ≥ 0 when the words with the extreme rows of the support are -/
theorem row_comb_nonneg (c : Nat × Nat × List Nat × List Nat × List (List Nat)) (hc : rowCertOK c = true)
    (n W : ℝ) (hn : 1 ≤ n) (hW : 2 * n - 1 ≤ W) (R : Matrix (Fin 20) (Fin 20) ℝ)
    (hsup : ∀ g ∈ c.2.2.1, 0 ≤ (mat (letterOf 1 g) n W * R) 0 19) :
    0 ≤ (mat (letterOf 1 c.2.1) n W * R) 0 19 := by
  simp only [rowCertOK, Bool.and_eq_true] at hc
  obtain ⟨-, hcert⟩ := hc
  have hl : (c.2.2.2.2.map decodeP).length = (c.2.2.1.map (fun g => rowZ (letterOf 1 g))).length := by
    simp only [certOK, Bool.and_eq_true, beq_iff_eq] at hcert; exact hcert.1.1
  have hs := signOK_sound _ _ (by simp only [certOK, Bool.and_eq_true] at hcert; exact hcert.1.2) n W hn hW
  rw [Matrix.mul_apply]
  have e1 : ∀ k : Fin 20, mat (letterOf 1 c.2.1) n W 0 k = (List.zipWith (fun p G =>
      Poly.eval (xs n W) p / Poly.eval (xs n W) (decodeP c.2.2.2.1) * mat G n W 0 k)
      (c.2.2.2.2.map decodeP) (c.2.2.1.map (fun g => rowZ (letterOf 1 g)))).sum := by
    intro k; rw [← mat_rowZ]; exact cert_entry _ _ _ _ hcert n W hn hW 0 k.val
  simp_rw [e1]
  rw [sum_zip_mul]
  have hsum : ∀ (ns : List Poly) (gs : List Nat), (∀ p ∈ ns, 0 ≤ Poly.eval (xs n W) p /
      Poly.eval (xs n W) (decodeP c.2.2.2.1)) → (∀ g ∈ gs, g ∈ c.2.2.1) →
      0 ≤ (List.zipWith (fun p G => Poly.eval (xs n W) p / Poly.eval (xs n W) (decodeP c.2.2.2.1) *
        ∑ k : Fin 20, mat G n W 0 k * R k 19) ns (gs.map (fun g => rowZ (letterOf 1 g)))).sum := by
    intro ns gs hns hgs
    induction ns generalizing gs with
    | nil => simp
    | cons p ns ih =>
      cases gs with
      | nil => simp
      | cons g gs =>
        simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
        refine add_nonneg (mul_nonneg (hns p List.mem_cons_self) ?_)
          (ih gs (fun p' hp' => hns p' (List.mem_cons_of_mem _ hp')) (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')))
        have := hsup g (hgs g List.mem_cons_self)
        rw [Matrix.mul_apply] at this
        simpa [mat_rowZ] using this
  exact hsum _ _ (fun p hp => hs.2 p hp) (fun g hg => hg)

/-- the certificates and the coverage of the open start generators of each level -/
def rowCover (l : Nat) : Bool := (shiftG 1 (l : Int)).all (fun g => (rowExt l).contains g ||
  rowCerts.any (fun c => c.1 == l && c.2.1 == g && rowCertOK c))

theorem rowCover_ok : rowCover 1 = true ∧ rowCover 2 = true := by constructor <;> decide +kernel

theorem rowExt_gens : (rowExt 1).all (fun g => (gensOf 1).contains g) = true ∧
    (rowExt 2).all (fun g => (gensOf 1).contains g) = true := by constructor <;> decide +kernel

end EL.Short
