/-
  Phase 24: polynomial expressions for the Kronecker test.

  A sum of products of tier factors (each factor a letter entry in (n, W), substituted n = 1 + a_t, W = B + w) is a
  polynomial `toP` in (a_0, a_1, a_2, w).  It is never expanded in a proof: the kernel evaluates the factors at the
  Kronecker point (`evZ`, GMP integers), and the exponent and coefficient bounds come from the expression (`dg`, `nA`).
  `tree_cn`: if the bounds hold and the value passes `kronOK`, the expression is ≥ 0 at every point with a, w ≥ 0.
-/
import EnzymeLoadingLean.KronCN

namespace EL.Kron
open EL

/-! ## formal operations (concatenating; used only in proofs) -/

def one : Poly := [(1, [])]
def scaleT (c : Int) (q : Poly) : Poly := q.map (fun s => (c * s.1, s.2))
def mulF (p q : Poly) : Poly := p.flatMap (fun t => q.map (fun s => (t.1 * s.1, addExp t.2 s.2)))
def powF (p : Poly) : Nat → Poly
  | 0 => one
  | k + 1 => mulF p (powF p k)
def monoF (imgs : List Poly) : Nat → Mono → Poly
  | _, [] => one
  | i, k :: e => mulF (powF (imgs.getD i one) k) (monoF imgs (i + 1) e)
def psubF (imgs : List Poly) (p : Poly) : Poly := p.flatMap (fun t => scaleT t.1 (monoF imgs 0 t.2))

theorem eval_flatMap (x : Nat → ℝ) (p : Poly) (f : Int × Mono → Poly) :
    Poly.eval x (p.flatMap f) = (p.map (fun t => Poly.eval x (f t))).sum := by
  induction p with
  | nil => simp [Poly.eval]
  | cons t p ih => simp [List.flatMap_cons, Poly.eval_append, ih]

theorem eval_scaleT (x : Nat → ℝ) (c : Int) (q : Poly) : Poly.eval x (scaleT c q) = c * Poly.eval x q := by
  induction q with
  | nil => simp [scaleT, Poly.eval]
  | cons s q ih => obtain ⟨d, f⟩ := s; simp only [scaleT, List.map_cons] at ih ⊢; simp [Poly.eval, ih]; ring

theorem eval_one (x : Nat → ℝ) : Poly.eval x one = 1 := by simp [one, Poly.eval, monoEval]

theorem eval_mapT (x : Nat → ℝ) (c : Int) (e : Mono) (q : Poly) :
    Poly.eval x (q.map (fun s => (c * s.1, addExp e s.2))) = c * monoEval x e * Poly.eval x q := by
  induction q with
  | nil => simp [Poly.eval]
  | cons s q ihq => obtain ⟨d, f⟩ := s; simp [Poly.eval, ihq, monoEval_addExp]; ring

theorem eval_mulF (x : Nat → ℝ) (p q : Poly) : Poly.eval x (mulF p q) = Poly.eval x p * Poly.eval x q := by
  unfold mulF; rw [eval_flatMap]
  induction p with
  | nil => simp [Poly.eval]
  | cons t p ih =>
    obtain ⟨c, e⟩ := t
    simp only [eval_mapT] at ih
    simp only [List.map_cons, List.sum_cons, eval_mapT, Poly.eval, ih]; ring

theorem eval_powF (x : Nat → ℝ) (p : Poly) (k : Nat) : Poly.eval x (powF p k) = Poly.eval x p ^ k := by
  induction k with
  | zero => simp [powF, eval_one]
  | succ k ih => rw [powF, eval_mulF, ih, pow_succ']

theorem eval_monoF (x : Nat → ℝ) (imgs : List Poly) : ∀ (i : Nat) (e : Mono),
    Poly.eval x (monoF imgs i e) = monoEval (fun j => Poly.eval x (imgs.getD (i + j) one)) e
  | _, [] => by simp [monoF, eval_one, monoEval]
  | i, k :: e => by
    rw [monoF, eval_mulF, eval_powF, eval_monoF x imgs (i + 1) e]
    simp only [monoEval, Nat.add_zero]
    congr 2; funext j; congr 2; omega

theorem psubF_cons (imgs : List Poly) (t : Int × Mono) (p : Poly) :
    psubF imgs (t :: p) = scaleT t.1 (monoF imgs 0 t.2) ++ psubF imgs p := by
  simp [psubF, List.flatMap_cons]

theorem eval_psubF (x : Nat → ℝ) (imgs : List Poly) (p : Poly) :
    Poly.eval x (psubF imgs p) = Poly.eval (fun j => Poly.eval x (imgs.getD j one)) p := by
  induction p with
  | nil => simp [psubF, Poly.eval]
  | cons t p ih =>
    obtain ⟨c, e⟩ := t
    rw [psubF_cons, Poly.eval_append, ih, eval_scaleT, eval_monoF]
    simp [Poly.eval]

/-! ## coefficient sizes -/

theorem normA_append (p q : Poly) : normA (p ++ q) = normA p + normA q := by simp [normA]

theorem normA_flatMap (p : Poly) (f : Int × Mono → Poly) :
    normA (p.flatMap f) = (p.map (fun t => normA (f t))).sum := by
  induction p with
  | nil => simp [normA]
  | cons t p ih => simp [List.flatMap_cons, normA_append, ih]

theorem normA_scaleT (c : Int) (q : Poly) : normA (scaleT c q) = c.natAbs * normA q := by
  induction q with
  | nil => simp [scaleT, normA]
  | cons s q ih => simp only [scaleT, List.map_cons, normA, List.sum_cons] at ih ⊢; rw [ih, Int.natAbs_mul]; ring

theorem normA_mapT (c : Int) (f : Int × Mono → Mono) (q : Poly) :
    normA (q.map (fun s => (c * s.1, f s))) = c.natAbs * normA q := by
  induction q with
  | nil => simp [normA]
  | cons s q ih => simp only [List.map_cons, normA, List.sum_cons] at ih ⊢; rw [ih, Int.natAbs_mul]; ring

theorem normA_mulF (p q : Poly) : normA (mulF p q) = normA p * normA q := by
  unfold mulF; rw [normA_flatMap]
  induction p with
  | nil => simp [normA]
  | cons t p ih =>
    simp only [normA_mapT] at ih
    simp only [List.map_cons, List.sum_cons, normA_mapT, ih]; simp only [normA, List.map_cons, List.sum_cons]; ring

theorem normA_powF (p : Poly) (k : Nat) : normA (powF p k) = normA p ^ k := by
  induction k with
  | zero => simp [powF, one, normA]
  | succ k ih => rw [powF, normA_mulF, ih, pow_succ']

def nmono : (Nat → Nat) → Mono → Nat
  | _, [] => 1
  | y, a :: e => y 0 ^ a * nmono (fun i => y (i + 1)) e

/-- Σ |c| Π y_v^e_v -/
def absEvalN (y : Nat → Nat) (p : Poly) : Nat := (p.map (fun t => t.1.natAbs * nmono y t.2)).sum

theorem normA_monoF (imgs : List Poly) : ∀ (i : Nat) (e : Mono),
    normA (monoF imgs i e) = nmono (fun j => normA (imgs.getD (i + j) one)) e
  | _, [] => by simp [monoF, one, normA, nmono]
  | i, k :: e => by
    rw [monoF, normA_mulF, normA_powF, normA_monoF imgs (i + 1) e]
    simp only [nmono, Nat.add_zero]
    congr 2; funext j; congr 2; omega

theorem normA_psubF (imgs : List Poly) (p : Poly) :
    normA (psubF imgs p) = absEvalN (fun j => normA (imgs.getD j one)) p := by
  unfold psubF absEvalN; rw [normA_flatMap]
  congr 1; apply List.map_congr_left; intro t _
  rw [normA_scaleT, normA_monoF]; simp

/-! ## exponents -/

/-- at most four variables, every exponent ≤ D -/
def Deg (D : Nat) (p : Poly) : Prop := ∀ t ∈ p, t.2.length ≤ 4 ∧ ∀ v, t.2.getD v 0 ≤ D

theorem addExp_getD : ∀ (e f : Mono) (v : Nat), (addExp e f).getD v 0 = e.getD v 0 + f.getD v 0
  | [], f, v => by simp [addExp]
  | a :: e, [], v => by cases v <;> simp [addExp]
  | a :: e, b :: f, v => by
    cases v with
    | zero => simp [addExp]
    | succ v => simp only [addExp, List.getD_cons_succ]; exact addExp_getD e f v

theorem addExp_length : ∀ (e f : Mono), (addExp e f).length = max e.length f.length
  | [], f => by simp [addExp]
  | a :: e, [] => by simp [addExp]
  | a :: e, b :: f => by simp [addExp, addExp_length e f, Nat.succ_max_succ]

theorem deg_mono {a b : Nat} {p : Poly} (h : Deg a p) (hab : a ≤ b) : Deg b p :=
  fun t ht => ⟨(h t ht).1, fun v => le_trans ((h t ht).2 v) hab⟩

theorem deg_mulF {a b : Nat} {p q : Poly} (hp : Deg a p) (hq : Deg b q) : Deg (a + b) (mulF p q) := by
  intro s hs
  simp only [mulF, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨t, ht, r, hr, rfl⟩ := hs
  refine ⟨by rw [addExp_length]; exact max_le (hp t ht).1 (hq r hr).1, fun v => ?_⟩
  rw [addExp_getD]; exact Nat.add_le_add ((hp t ht).2 v) ((hq r hr).2 v)

theorem deg_one : Deg 0 one := by
  intro t ht; simp [one] at ht; subst ht; exact ⟨by simp, fun v => by cases v <;> simp⟩

theorem deg_powF {a : Nat} {p : Poly} (hp : Deg a p) : ∀ k, Deg (k * a) (powF p k)
  | 0 => by simpa [powF] using deg_one
  | k + 1 => by rw [powF]; exact deg_mono (deg_mulF hp (deg_powF hp k)) (by ring_nf; omega)

theorem deg_monoF (imgs : List Poly) (himg : ∀ j, Deg 1 (imgs.getD j one)) :
    ∀ (i : Nat) (e : Mono), Deg e.sum (monoF imgs i e)
  | _, [] => by simpa [monoF] using deg_one
  | i, k :: e => by
    rw [monoF]
    exact deg_mono (deg_mulF (deg_powF (himg i) k) (deg_monoF imgs himg (i + 1) e)) (by simp)

theorem deg_psubF (imgs : List Poly) (himg : ∀ j, Deg 1 (imgs.getD j one)) (D : Nat) (p : Poly)
    (hp : ∀ t ∈ p, t.2.sum ≤ D) : Deg D (psubF imgs p) := by
  intro s hs
  simp only [psubF, scaleT, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨t, ht, r, hr, rfl⟩ := hs
  exact deg_mono (deg_monoF imgs himg 0 t.2) (hp t ht) r hr

/-! ## expressions -/

inductive KE where
  | fac (t : Nat) (p : Poly)
  | add (a b : KE)
  | mul (a b : KE)

def toP (img : Nat → List Poly) : KE → Poly
  | .fac t p => psubF (img t) p
  | .add a b => toP img a ++ toP img b
  | .mul a b => mulF (toP img a) (toP img b)

def nA (img : Nat → List Poly) : KE → Nat
  | .fac t p => absEvalN (fun j => normA ((img t).getD j one)) p
  | .add a b => nA img a + nA img b
  | .mul a b => nA img a * nA img b

def mdeg (p : Poly) : Nat := (p.map (fun t => t.2.sum)).foldr max 0

def dg : KE → Nat
  | .fac _ p => mdeg p
  | .add a b => max (dg a) (dg b)
  | .mul a b => dg a + dg b

/-- the value of an expression from the values of the factors (real) -/
noncomputable def evR (y : Nat → Nat → ℝ) : KE → ℝ
  | .fac t p => Poly.eval (y t) p
  | .add a b => evR y a + evR y b
  | .mul a b => evR y a * evR y b

/-- the value of an expression from the values of the factors (integer) -/
def evZ (y : Nat → Nat → Int) : KE → Int
  | .fac t p => evalZ (y t) p
  | .add a b => evZ y a + evZ y b
  | .mul a b => evZ y a * evZ y b

theorem le_mdeg (p : Poly) : ∀ t ∈ p, t.2.sum ≤ mdeg p := by
  induction p with
  | nil => simp
  | cons s p ih =>
    intro t ht
    simp only [mdeg, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 ht with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih t h) (le_max_right _ _)

theorem normA_toP (img : Nat → List Poly) : ∀ e, normA (toP img e) = nA img e
  | .fac t p => normA_psubF _ p
  | .add a b => by simp [toP, nA, normA_append, normA_toP img a, normA_toP img b]
  | .mul a b => by simp [toP, nA, normA_mulF, normA_toP img a, normA_toP img b]

theorem deg_toP (img : Nat → List Poly) (himg : ∀ t j, Deg 1 ((img t).getD j one)) :
    ∀ e, Deg (dg e) (toP img e)
  | .fac t p => deg_psubF _ (himg t) _ p (le_mdeg p)
  | .add a b => by
    intro s hs; simp only [toP, List.mem_append] at hs
    rcases hs with h | h
    · exact deg_mono (deg_toP img himg a) (le_max_left _ _) s h
    · exact deg_mono (deg_toP img himg b) (le_max_right _ _) s h
  | .mul a b => deg_mulF (deg_toP img himg a) (deg_toP img himg b)

theorem eval_toP (img : Nat → List Poly) (x : Nat → ℝ) :
    ∀ e, Poly.eval x (toP img e) = evR (fun t j => Poly.eval x ((img t).getD j one)) e
  | .fac t p => eval_psubF x _ p
  | .add a b => by simp [toP, evR, Poly.eval_append, eval_toP img x a, eval_toP img x b]
  | .mul a b => by simp [toP, evR, eval_mulF, eval_toP img x a, eval_toP img x b]

theorem evR_cast (y : Nat → Nat → Int) : ∀ e, ((evZ y e : Int) : ℝ) = evR (fun t j => (y t j : ℝ)) e
  | .fac t p => evalZ_cast _ p
  | .add a b => by simp [evZ, evR, evR_cast y a, evR_cast y b]
  | .mul a b => by simp [evZ, evR, evR_cast y a, evR_cast y b]

/-- the Kronecker value of an expression from the Kronecker values of its factors -/
theorem evalZ_toP (img : Nat → List Poly) (S w : Nat) (e : KE) :
    evalZ (Xk S w) (toP img e) = evZ (fun t j => evalZ (Xk S w) ((img t).getD j one)) e := by
  have h := evR_cast (fun t j => evalZ (Xk S w) ((img t).getD j one)) e
  have h2 := eval_toP img (fun v => ((Xk S w v : Int) : ℝ)) e
  rw [← evalZ_cast] at h2
  have h3 : (fun t j => ((evalZ (Xk S w) ((img t).getD j one) : Int) : ℝ)) =
      (fun t j => Poly.eval (fun v => ((Xk S w v : Int) : ℝ)) ((img t).getD j one)) := by
    funext t j; exact evalZ_cast _ _
  rw [h3, ← h2] at h
  exact_mod_cast h.symm

/-- **the Kronecker test for an expression** -/
theorem tree_cn (img : Nat → List Poly) (himg : ∀ t j, Deg 1 ((img t).getD j one)) (S w : Nat) (hw : 1 ≤ w)
    (e : KE) (hdg : dg e < S) (hH : nA img e < 2 ^ (w - 1))
    (hchk : kronOK S w (evZ (fun t j => evalZ (Xk S w) ((img t).getD j one)) e) = true)
    (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ evR (fun t j => Poly.eval x ((img t).getD j one)) e := by
  rw [← eval_toP]
  refine kron_cn S w (by omega) hw (toP img e) (fun t ht => ?_) (by rw [normA_toP]; exact hH)
    (by rw [evalZ_toP]; exact hchk) x hx
  obtain ⟨h1, h2⟩ := deg_toP img himg e t ht
  exact ⟨h1, fun v _ => lt_of_le_of_lt (h2 v) hdg⟩

/-! ## exponents per variable (Phase 26) -/

/-- at most four variables, the exponent of variable v ≤ D v -/
def DegP (D : Nat → Nat) (p : Poly) : Prop := ∀ t ∈ p, t.2.length ≤ 4 ∧ ∀ v, t.2.getD v 0 ≤ D v

def mdegV (v : Nat) (p : Poly) : Nat := (p.map (fun t => t.2.getD v 0)).foldr max 0

theorem le_mdegV (v : Nat) (p : Poly) : ∀ t ∈ p, t.2.getD v 0 ≤ mdegV v p := by
  induction p with
  | nil => simp
  | cons s p ih =>
    intro t ht
    simp only [mdegV, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 ht with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih t h) (le_max_right _ _)

def lenOK (p : Poly) : Bool := p.all (fun t => decide (t.2.length ≤ 4))

theorem degP_mono {D E : Nat → Nat} {p : Poly} (h : DegP D p) (hDE : ∀ v, D v ≤ E v) : DegP E p :=
  fun t ht => ⟨(h t ht).1, fun v => le_trans ((h t ht).2 v) (hDE v)⟩

theorem degP_mulF {D E : Nat → Nat} {p q : Poly} (hp : DegP D p) (hq : DegP E q) :
    DegP (fun v => D v + E v) (mulF p q) := by
  intro s hs
  simp only [mulF, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨t, ht, r, hr, rfl⟩ := hs
  refine ⟨by rw [addExp_length]; exact max_le (hp t ht).1 (hq r hr).1, fun v => ?_⟩
  rw [addExp_getD]; exact Nat.add_le_add ((hp t ht).2 v) ((hq r hr).2 v)

theorem degP_one : DegP (fun _ => 0) one := by
  intro t ht; simp [one] at ht; subst ht; exact ⟨by simp, fun v => by cases v <;> simp⟩

theorem degP_img (p : Poly) (hp : lenOK p = true) : DegP (fun v => mdegV v p) p := fun t ht =>
  ⟨by simpa using List.all_eq_true.1 hp t ht, fun v => le_mdegV v p t ht⟩

theorem degP_powF {D : Nat → Nat} {p : Poly} (hp : DegP D p) : ∀ k, DegP (fun v => k * D v) (powF p k)
  | 0 => by simpa [powF] using degP_one
  | k + 1 => by
    rw [powF]; exact degP_mono (degP_mulF hp (degP_powF hp k)) (fun v => by ring_nf; omega)

/-- the exponent bound of a substituted monomial -/
def wdeg (imgs : List Poly) (v : Nat) : Nat → Mono → Nat
  | _, [] => 0
  | i, k :: e => k * mdegV v (imgs.getD i one) + wdeg imgs v (i + 1) e

theorem degP_monoF (imgs : List Poly) (himg : ∀ j, lenOK (imgs.getD j one) = true) :
    ∀ (i : Nat) (e : Mono), DegP (fun v => wdeg imgs v i e) (monoF imgs i e)
  | _, [] => by simpa [monoF, wdeg] using degP_one
  | i, k :: e => by
    rw [monoF]
    exact degP_mono (degP_mulF (degP_powF (degP_img _ (himg i)) k) (degP_monoF imgs himg (i + 1) e))
      (fun v => by simp [wdeg])

def fdeg (imgs : List Poly) (p : Poly) (v : Nat) : Nat := (p.map (fun t => wdeg imgs v 0 t.2)).foldr max 0

theorem le_fdeg (imgs : List Poly) (p : Poly) (v : Nat) : ∀ t ∈ p, wdeg imgs v 0 t.2 ≤ fdeg imgs p v := by
  induction p with
  | nil => simp
  | cons s p ih =>
    intro t ht
    simp only [fdeg, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 ht with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih t h) (le_max_right _ _)

theorem degP_psubF (imgs : List Poly) (himg : ∀ j, lenOK (imgs.getD j one) = true) (p : Poly) :
    DegP (fdeg imgs p) (psubF imgs p) := by
  intro s hs
  simp only [psubF, scaleT, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨t, ht, r, hr, rfl⟩ := hs
  exact degP_mono (degP_monoF imgs himg 0 t.2) (fun v => le_fdeg imgs p v t ht) r hr

/-- the exponent bound of an expression, per variable -/
def dgV (img : Nat → List Poly) : KE → Nat → Nat
  | .fac t p => fdeg (img t) p
  | .add a b => fun v => max (dgV img a v) (dgV img b v)
  | .mul a b => fun v => dgV img a v + dgV img b v

theorem degP_toP (img : Nat → List Poly) (himg : ∀ t j, lenOK ((img t).getD j one) = true) :
    ∀ e, DegP (dgV img e) (toP img e)
  | .fac t p => degP_psubF _ (himg t) p
  | .add a b => by
    intro s hs; simp only [toP, List.mem_append] at hs
    rcases hs with h | h
    · exact degP_mono (degP_toP img himg a) (fun v => le_max_left _ _) s h
    · exact degP_mono (degP_toP img himg b) (fun v => le_max_right _ _) s h
  | .mul a b => degP_mulF (degP_toP img himg a) (degP_toP img himg b)

/-- **the Kronecker test for an expression, exponent bounds per variable** -/
theorem tree_cnV (img : Nat → List Poly) (himg : ∀ t j, lenOK ((img t).getD j one) = true) (S w : Nat) (hw : 1 ≤ w)
    (e : KE) (hS : 0 < S) (hdg : ∀ v < 4, dgV img e v < S) (hH : nA img e < 2 ^ (w - 1))
    (hchk : kronOK S w (evZ (fun t j => evalZ (Xk S w) ((img t).getD j one)) e) = true)
    (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ evR (fun t j => Poly.eval x ((img t).getD j one)) e := by
  rw [← eval_toP]
  refine kron_cn S w hS hw (toP img e) (fun t ht => ?_) (by rw [normA_toP]; exact hH)
    (by rw [evalZ_toP]; exact hchk) x hx
  obtain ⟨h1, h2⟩ := degP_toP img himg e t ht
  exact ⟨h1, fun v hv => lt_of_le_of_lt (h2 v) (hdg v hv)⟩

/-- **the positivity test for an expression** -/
theorem tree_posV (img : Nat → List Poly) (himg : ∀ t j, lenOK ((img t).getD j one) = true) (S w : Nat) (hw : 1 ≤ w)
    (e : KE) (hS : 0 < S) (hdg : ∀ v < 4, dgV img e v < S) (hH : nA img e < 2 ^ (w - 1))
    (hchk : kronPos S w (evZ (fun t j => evalZ (Xk S w) ((img t).getD j one)) e) = true)
    (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 < evR (fun t j => Poly.eval x ((img t).getD j one)) e := by
  rw [← eval_toP]
  refine kron_pos S w hS hw (toP img e) (fun t ht => ?_) (by rw [normA_toP]; exact hH)
    (by rw [evalZ_toP]; exact hchk) x hx
  obtain ⟨h1, h2⟩ := degP_toP img himg e t ht
  exact ⟨h1, fun v hv => lt_of_le_of_lt (h2 v) (hdg v hv)⟩

end EL.Kron
