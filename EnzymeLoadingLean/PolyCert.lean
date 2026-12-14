/-
  Enzyme Loading — Priority 8, Phase 01.
  A reflective checker for "nonnegative coefficients + nonnegative rational multipliers" certificates,
  and its soundness theorem.

  Certificate meaning.  Variables x_0, x_1, ... range over the nonnegative reals.  Given a target T and base
  inequalities G_0, ..., G_{r-1} (each assumed >= 0), a certificate is a positive integer D and a list of
  triples (j, m, e) with m a natural number and e a monomial; it asserts that

      D * T - sum (m * x^e * G_j)          (the residual)

  has only nonnegative coefficients.  Then T >= 0 whenever every x_i >= 0 and every G_j >= 0: the multipliers
  m / D are nonnegative rationals.  The checker recomputes the residual from T and the G_j (given as expressions,
  `Expr`) and inspects its coefficients; nothing computed outside Lean is trusted.
-/
import Mathlib.Tactic

namespace EL

/-! ## Sparse polynomials with integer coefficients -/

/-- An exponent vector: entry `i` is the exponent of the variable `x i`. -/
abbrev Mono := List Nat
/-- A polynomial as a list of terms (coefficient, exponent vector); repeated monomials are allowed. -/
abbrev Poly := List (Int × Mono)

def addExp : Mono → Mono → Mono
  | [], f => f
  | a :: e, [] => a :: e
  | a :: e, b :: f => (a + b) :: addExp e f

/-- `monoEval x e = Π_i x_i ^ e_i`. -/
def monoEval (x : Nat → ℝ) : Mono → ℝ
  | [] => 1
  | a :: e => x 0 ^ a * monoEval (fun i => x (i + 1)) e

theorem monoEval_addExp (e f : Mono) (x : Nat → ℝ) :
    monoEval x (addExp e f) = monoEval x e * monoEval x f := by
  induction e generalizing f x with
  | nil => simp [addExp, monoEval]
  | cons a e ih =>
    cases f with
    | nil => simp [addExp, monoEval]
    | cons b f => simp only [addExp, monoEval, ih, pow_add]; ring

theorem monoEval_nonneg (e : Mono) (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ monoEval x e := by
  induction e generalizing x with
  | nil => simp [monoEval]
  | cons a e ih => exact mul_nonneg (pow_nonneg (hx 0) a) (ih _ (fun i => hx (i + 1)))

def varMono : Nat → Mono
  | 0 => [1]
  | i + 1 => 0 :: varMono i

theorem monoEval_varMono (i : Nat) (x : Nat → ℝ) : monoEval x (varMono i) = x i := by
  induction i generalizing x with
  | zero => simp [varMono, monoEval]
  | succ i ih => simp [varMono, monoEval, ih]

def Poly.eval (x : Nat → ℝ) : Poly → ℝ
  | [] => 0
  | (c, e) :: p => (c : ℝ) * monoEval x e + Poly.eval x p

theorem Poly.eval_append (x : Nat → ℝ) (p q : Poly) : Poly.eval x (p ++ q) = Poly.eval x p + Poly.eval x q := by
  induction p with
  | nil => simp [Poly.eval]
  | cons t p ih => obtain ⟨c, e⟩ := t; simp only [List.cons_append, Poly.eval, ih]; ring

/-- Multiply a polynomial by the term `c * x^e`. -/
def mulTerm (c : Int) (e : Mono) : Poly → Poly
  | [] => []
  | (d, f) :: p => (c * d, addExp e f) :: mulTerm c e p

theorem Poly.eval_mulTerm (x : Nat → ℝ) (c : Int) (e : Mono) (p : Poly) :
    Poly.eval x (mulTerm c e p) = (c : ℝ) * monoEval x e * Poly.eval x p := by
  induction p with
  | nil => simp [mulTerm, Poly.eval]
  | cons t p ih =>
    obtain ⟨d, f⟩ := t
    simp only [mulTerm, Poly.eval, ih, monoEval_addExp, Int.cast_mul]; ring

/-- Insert a term, merging it with a term of the same monomial if there is one. -/
def insertT (t : Int × Mono) : Poly → Poly
  | [] => [t]
  | (d, f) :: p => if t.2 == f then (t.1 + d, f) :: p else (d, f) :: insertT t p

theorem Poly.eval_insertT (x : Nat → ℝ) (t : Int × Mono) (p : Poly) :
    Poly.eval x (insertT t p) = (t.1 : ℝ) * monoEval x t.2 + Poly.eval x p := by
  induction p with
  | nil => simp [insertT, Poly.eval]
  | cons s p ih =>
    obtain ⟨d, f⟩ := s
    by_cases h : t.2 = f
    · subst h; simp only [insertT, beq_self_eq_true, ite_true, Poly.eval, Int.cast_add]; ring
    · have : (t.2 == f) = false := by simpa using h
      simp only [insertT, this, Bool.false_eq_true, ite_false, Poly.eval, ih]; ring

/-- Combine like terms by insertion (kept for unsorted input; soundness only uses `eval_norm`). -/
def norm : Poly → Poly
  | [] => []
  | t :: p => insertT t (norm p)

theorem Poly.eval_norm (x : Nat → ℝ) (p : Poly) : Poly.eval x (norm p) = Poly.eval x p := by
  induction p with
  | nil => rfl
  | cons t p ih => obtain ⟨c, e⟩ := t; simp only [norm, Poly.eval_insertT, ih, Poly.eval]

/-! Sorted merge (completeness only: the lemmas below hold for any input order). -/

/-- Lexicographic order on exponent vectors (equal to the padded lex order when there are no trailing zeros,
hence a monomial order: `mulTerm` keeps sorted lists sorted). -/
def monoLt : Mono → Mono → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: e, b :: f => Nat.blt a b || (Nat.beq a b && monoLt e f)

def merge : Poly → Poly → Poly
  | [], q => q
  | t :: p, q => mergeIn t p (merge p) q
where
  mergeIn (t : Int × Mono) (p : Poly) (rec : Poly → Poly) : Poly → Poly
    | [] => t :: p
    | s :: q =>
      if t.2 == s.2 then (if t.1 + s.1 == 0 then rec q else (t.1 + s.1, s.2) :: rec q)
      else if monoLt t.2 s.2 then t :: rec (s :: q)
      else s :: mergeIn t p rec q

theorem Poly.eval_mergeIn (x : Nat → ℝ) (t : Int × Mono) (p : Poly) (rec : Poly → Poly)
    (hrec : ∀ q, Poly.eval x (rec q) = Poly.eval x p + Poly.eval x q) (q : Poly) :
    Poly.eval x (merge.mergeIn t p rec q) = Poly.eval x (t :: p) + Poly.eval x q := by
  obtain ⟨c, e⟩ := t
  induction q with
  | nil => simp [merge.mergeIn, Poly.eval]
  | cons s q ih =>
    obtain ⟨d, f⟩ := s
    simp only [merge.mergeIn]
    by_cases h : e = f
    · subst h
      by_cases hz : c + d = 0
      · have hz' : (c + d : ℝ) = 0 := by exact_mod_cast hz
        simp only [beq_self_eq_true, ite_true, hz, hrec, Poly.eval]
        linear_combination (-1 : ℝ) * monoEval x e * hz'
      · have : (c + d == 0) = false := by simpa using hz
        simp only [beq_self_eq_true, ite_true, this, Bool.false_eq_true, ite_false, hrec, Poly.eval, Int.cast_add]
        ring
    · have : (e == f) = false := by simpa using h
      simp only [this, Bool.false_eq_true, ite_false]
      split
      · simp only [Poly.eval, hrec]; ring
      · simp only [Poly.eval, ih]; ring

theorem Poly.eval_merge (x : Nat → ℝ) (p q : Poly) : Poly.eval x (merge p q) = Poly.eval x p + Poly.eval x q := by
  induction p generalizing q with
  | nil => simp [merge, Poly.eval]
  | cons t p ih => simp only [merge]; exact Poly.eval_mergeIn x t p _ ih q

def Poly.mul (p q : Poly) : Poly := p.foldr (fun t acc => merge (mulTerm t.1 t.2 q) acc) []

theorem Poly.eval_mul (x : Nat → ℝ) (p q : Poly) : Poly.eval x (Poly.mul p q) = Poly.eval x p * Poly.eval x q := by
  induction p with
  | nil => simp [Poly.mul, Poly.eval]
  | cons t p ih =>
    obtain ⟨c, e⟩ := t
    simp only [Poly.mul, List.foldr_cons] at ih ⊢
    rw [Poly.eval_merge, Poly.eval_mulTerm, ih]; simp only [Poly.eval]; ring

/-- Coefficient test by pattern matching (no decidable-order instance is unfolded). -/
def nonnegCoeff : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

theorem nonnegCoeff_spec (c : Int) (h : nonnegCoeff c = true) : 0 ≤ c := by
  cases c with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => simp [nonnegCoeff] at h

def allNonneg : Poly → Bool
  | [] => true
  | (c, _) :: p => nonnegCoeff c && allNonneg p

theorem Poly.eval_nonneg (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) (p : Poly) (h : allNonneg p = true) :
    0 ≤ Poly.eval x p := by
  induction p with
  | nil => simp [Poly.eval]
  | cons t p ih =>
    obtain ⟨c, e⟩ := t
    simp only [allNonneg, Bool.and_eq_true] at h
    simp only [Poly.eval]
    exact add_nonneg (mul_nonneg (by exact_mod_cast nonnegCoeff_spec c h.1) (monoEval_nonneg e x hx)) (ih h.2)

/-- Every coefficient is zero (used only for the alignment cross-checks). -/
def allZero : Poly → Bool
  | [] => true
  | (c, _) :: p => (c == 0) && allZero p

theorem Poly.eval_zero_of_allZero (x : Nat → ℝ) (p : Poly) (h : allZero p = true) : Poly.eval x p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨c, e⟩ := t
    simp only [allZero, Bool.and_eq_true, beq_iff_eq] at h
    simp [Poly.eval, h.1, ih h.2]

/-! ## Expressions (the statements are written with these) -/

inductive Expr where
  | const : Int → Expr
  | var : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | neg : Expr → Expr
  /-- a polynomial already expanded (Phase 02: cached expansions, each proved equal to its expression) -/
  | atom : Poly → Expr
  deriving Inhabited

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : Sub Expr := ⟨fun a b => Expr.add a (Expr.neg b)⟩
instance (n : Nat) : OfNat Expr n := ⟨Expr.const n⟩

def Expr.pow (e : Expr) : Nat → Expr
  | 0 => Expr.const 1
  | k + 1 => Expr.mul (Expr.pow e k) e

instance : HPow Expr Nat Expr := ⟨Expr.pow⟩

def Expr.eval (x : Nat → ℝ) : Expr → ℝ
  | const c => c
  | var i => x i
  | add a b => a.eval x + b.eval x
  | mul a b => a.eval x * b.eval x
  | neg a => -a.eval x
  | atom p => Poly.eval x p

@[simp] theorem Expr.eval_add' (x : Nat → ℝ) (a b : Expr) : (a + b).eval x = a.eval x + b.eval x := rfl
@[simp] theorem Expr.eval_mul' (x : Nat → ℝ) (a b : Expr) : (a * b).eval x = a.eval x * b.eval x := rfl
@[simp] theorem Expr.eval_sub' (x : Nat → ℝ) (a b : Expr) : (a - b).eval x = a.eval x - b.eval x := by
  show a.eval x + -b.eval x = _; ring
@[simp] theorem Expr.eval_neg' (x : Nat → ℝ) (a : Expr) : (-a).eval x = -a.eval x := rfl
@[simp] theorem Expr.eval_atom (x : Nat → ℝ) (p : Poly) : (Expr.atom p).eval x = Poly.eval x p := rfl
@[simp] theorem Expr.eval_var (x : Nat → ℝ) (i : Nat) : (Expr.var i).eval x = x i := rfl
@[simp] theorem Expr.eval_const (x : Nat → ℝ) (c : Int) : (Expr.const c).eval x = c := rfl

@[simp] theorem Expr.eval_ofNat (x : Nat → ℝ) (n : Nat) : (no_index (OfNat.ofNat n : Expr)).eval x = n := by
  show ((n : Int) : ℝ) = _; simp
@[simp] theorem Expr.eval_pow (x : Nat → ℝ) (a : Expr) (k : Nat) : (a ^ k).eval x = a.eval x ^ k := by
  show (Expr.pow a k).eval x = _
  induction k with
  | zero => simp [Expr.pow, Expr.eval]
  | succ k ih => simp only [Expr.pow, Expr.eval, ih, pow_succ]

def Expr.toPoly : Expr → Poly
  | const c => [(c, [])]
  | var i => [(1, varMono i)]
  | add a b => merge a.toPoly b.toPoly
  | mul a b => Poly.mul a.toPoly b.toPoly
  | neg a => mulTerm (-1) [] a.toPoly
  | atom p => p

theorem Expr.eval_toPoly (x : Nat → ℝ) (e : Expr) : Poly.eval x e.toPoly = e.eval x := by
  induction e with
  | const c => simp [Expr.toPoly, Poly.eval, monoEval, Expr.eval]
  | var i => simp [Expr.toPoly, Poly.eval, monoEval_varMono, Expr.eval]
  | add a b iha ihb => simp [Expr.toPoly, Poly.eval_merge, iha, ihb, Expr.eval]
  | mul a b iha ihb => simp [Expr.toPoly, Poly.eval_mul, iha, ihb, Expr.eval]
  | neg a ih => simp [Expr.toPoly, Poly.eval_mulTerm, ih, monoEval, Expr.eval]
  | atom p => rfl

/-- An expression and its expansion evaluate alike, so a proved expansion `e.toPoly = p` lets `atom p` replace `e`. -/
theorem Expr.eval_of_toPoly_eq (x : Nat → ℝ) (e : Expr) (p : Poly) (h : e.toPoly = p) :
    (Expr.atom p).eval x = e.eval x := by rw [Expr.eval_atom, ← h, Expr.eval_toPoly]

/-! ## Certificates -/

/-- A multiplier `(j, m, e)` stands for `(m / den) * x^e * base[j]`. -/
structure Cert where
  target : Expr
  base : List Expr
  den : Nat
  mult : List (Nat × Nat × Mono)

def subtracted (B : List Poly) : List (Nat × Nat × Mono) → Poly
  | [] => []
  | (j, m, e) :: r => merge (mulTerm (-(m : Int)) e (B.getD j [])) (subtracted B r)

def Cert.residual (c : Cert) : Poly :=
  merge (mulTerm (c.den : Int) [] c.target.toPoly) (subtracted (c.base.map Expr.toPoly) c.mult)

def Cert.check (c : Cert) : Bool :=
  (0 < c.den : Bool) && allNonneg c.residual

theorem subtracted_nonpos (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) (B : List Poly)
    (hB : ∀ j, 0 ≤ Poly.eval x (B.getD j [])) (M : List (Nat × Nat × Mono)) :
    Poly.eval x (subtracted B M) ≤ 0 := by
  induction M with
  | nil => simp [subtracted, Poly.eval]
  | cons t r ih =>
    obtain ⟨j, m, e⟩ := t
    simp only [subtracted, Poly.eval_merge, Poly.eval_mulTerm]
    have h1 : 0 ≤ (m : ℝ) * monoEval x e * Poly.eval x (B.getD j []) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (monoEval_nonneg e x hx)) (hB j)
    push_cast
    linarith

/-- **Soundness.**  If the certificate checks, the target is nonnegative at every point with nonnegative
coordinates where all base expressions are nonnegative. -/
theorem Cert.sound (c : Cert) (h : c.check = true) (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hB : ∀ g ∈ c.base, 0 ≤ g.eval x) : 0 ≤ c.target.eval x := by
  simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hres := Poly.eval_nonneg x hx _ h.2
  simp only [Cert.residual, Poly.eval_merge, Poly.eval_mulTerm, Expr.eval_toPoly] at hres
  have hBj : ∀ j, 0 ≤ Poly.eval x ((c.base.map Expr.toPoly).getD j []) := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases hj : (c.base.map Expr.toPoly)[j]? with
    | none => simp [Poly.eval]
    | some q =>
      simp only [Option.getD_some]
      rw [List.getElem?_map] at hj
      cases hg : c.base[j]? with
      | none => simp [hg] at hj
      | some g =>
        simp only [hg, Option.map_some, Option.some.injEq] at hj
        subst hj; rw [Expr.eval_toPoly]; exact hB g (List.mem_of_getElem? hg)
  have hs := subtracted_nonpos x hx _ hBj c.mult
  have hd : (0 : ℝ) < c.den := by exact_mod_cast h.1
  have : 0 ≤ (c.den : ℝ) * c.target.eval x := by
    simp only [monoEval, Int.cast_natCast, mul_one] at hres; linarith
  exact (mul_nonneg_iff_of_pos_left hd).mp this

/-- Alignment helper: two expressions are equal as functions if their difference normalizes to zero. -/
def sameExpr (a b : Expr) : Bool := allZero (a - b).toPoly

theorem sameExpr_sound (a b : Expr) (h : sameExpr a b = true) (x : Nat → ℝ) : a.eval x = b.eval x := by
  have := Poly.eval_zero_of_allZero x _ h
  rw [Expr.eval_toPoly, Expr.eval_sub'] at this
  linarith

/-! ## Phase 02: absolute values and the strict certificate format -/

def absPoly (p : Poly) : Poly := p.map (fun t => ((t.1.natAbs : Int), t.2))

theorem Poly.abs_eval_le (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) (p : Poly) :
    |Poly.eval x p| ≤ Poly.eval x (absPoly p) := by
  induction p with
  | nil => simp [Poly.eval, absPoly]
  | cons t p ih =>
    obtain ⟨c, e⟩ := t
    simp only [absPoly, List.map_cons] at ih ⊢
    simp only [Poly.eval]
    have hm := monoEval_nonneg e x hx
    have hc : |(c : ℝ)| = ((c.natAbs : Int) : ℝ) := by rw [Int.natCast_natAbs, Int.cast_abs]
    calc |(c : ℝ) * monoEval x e + Poly.eval x p| ≤ |(c : ℝ) * monoEval x e| + |Poly.eval x p| := abs_add_le _ _
      _ ≤ ((c.natAbs : Int) : ℝ) * monoEval x e + Poly.eval x (List.map (fun t => ((t.1.natAbs : Int), t.2)) p) := by
        rw [abs_mul, abs_of_nonneg hm, hc]; linarith

/-- canonical exponent vector over `n` variables: at most `n` entries and no trailing zero -/
def canonMono (n : Nat) (e : Mono) : Bool := Nat.ble e.length n && (e.getLast? != some 0)

/-- Strict check (Phase 02): the Phase 01 check, plus every multiplier index inside the base list and every
multiplier monomial canonical over `n` variables.  Natural-number numerators make negative multipliers
unrepresentable. -/
def Cert.checkStrict (n : Nat) (c : Cert) : Bool :=
  c.check && c.mult.all (fun t => Nat.blt t.1 c.base.length && canonMono n t.2.2)

theorem Cert.sound_strict (n : Nat) (c : Cert) (h : c.checkStrict n = true) (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hB : ∀ g ∈ c.base, 0 ≤ g.eval x) : 0 ≤ c.target.eval x := by
  simp only [Cert.checkStrict, Bool.and_eq_true] at h
  exact Cert.sound c h.1 x hx hB

end EL
