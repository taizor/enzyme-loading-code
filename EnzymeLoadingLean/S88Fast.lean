/-
  Phase 02: the S88 (C1) statement with shared expansions (cached atoms), its connection to the Phase 01
  statement `stmt`, and the crude family lemma.

  * `UData`: a U part (s_f, s_1, s_2) as three polynomials in (a, b, c, W) = variables 0..3.
  * `Cache`: the expansions of W = z - 1, X2, Z2, P2 and the 11 constraints G for one parity.  A cache is used
    only through `Cache.ok`, which says that it equals the expansion of the hand transcription (S88Forms); each
    `Cache.ok` is proved by the kernel once (S88Cache.lean).  Nothing computed outside Lean is trusted.
  * `stmt_fast`: under `Cache.ok`, the cached statement has the same target value and equivalent hypotheses
    as `stmt`.
  * `crude_family`: for every U part with `crudeOK` (one coefficient test per parity), all 8 pieces hold.
-/
import EnzymeLoadingLean.S88Forms

namespace EL.S88
open Expr

/-! ## Compact storage of polynomial data (decoding only; a decoded cache is trusted only through `Cache.ok`) -/

/-- base 256 digits: the exponents of the variables 0..k-1 -/
def decodeExps : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => (n % 256) :: decodeExps k (n / 256)

def trimZeros (e : List Nat) : List Nat := (e.reverse.dropWhile (· == 0)).reverse

/-- a term stored as `exps + 256^7 * (2 |c| + [c < 0])` -/
def decodeTerm (n : Nat) : Int × Mono :=
  let r := n / 72057594037927936
  let m : Int := ((r / 2 : Nat) : Int)
  ((if r % 2 == 1 then -m else m), trimZeros (decodeExps 7 n))

def decodeP (l : List Nat) : Poly := l.map decodeTerm

/-! ## U parts as data -/

def monoExpr : List Expr → Mono → Expr
  | _, [] => 1
  | [], _ :: _ => 1
  | a :: as, k :: e => a ^ k * monoExpr as e

def substP (args : List Expr) : Poly → Expr
  | [] => 0
  | (c, e) :: p => Expr.const c * monoExpr args e + substP args p

/-- Pointwise equal values. -/
def EqAt (x : Nat → ℝ) (a b : Expr) : Prop := a.eval x = b.eval x

theorem monoExpr_congr (x : Nat → ℝ) : ∀ (as bs : List Expr), List.Forall₂ (EqAt x) as bs → ∀ e,
    (monoExpr as e).eval x = (monoExpr bs e).eval x
  | [], [], _, [] => rfl
  | [], [], _, _ :: _ => rfl
  | _ :: _, _ :: _, _, [] => rfl
  | a :: as, b :: bs, h, k :: e => by
    cases h with
    | cons hab h' =>
      simp only [monoExpr, Expr.eval_mul', Expr.eval_pow]
      rw [show a.eval x = b.eval x from hab, monoExpr_congr x as bs h' e]

theorem substP_congr (x : Nat → ℝ) (as bs : List Expr) (h : List.Forall₂ (EqAt x) as bs) (p : Poly) :
    (substP as p).eval x = (substP bs p).eval x := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨c, e⟩ := t
    simp only [substP, Expr.eval_add', Expr.eval_mul', ih, monoExpr_congr x as bs h e]

structure UData where
  sf : Poly
  s1 : Poly
  s2 : Poly

def uOf (d : UData) (a b c W : Expr) : Expr × Expr × Expr :=
  (substP [a, b, c, W] d.sf, substP [a, b, c, W] d.s1, substP [a, b, c, W] d.s2)

/-! ## The hand-transcribed pieces of `stmt`, named -/

def F (todd : Bool) := forms (1 + A) (1 + B) (1 + C) todd
def formsW (todd : Bool) : Expr := (F todd).2.2.2.1
def formsG (todd : Bool) : List Expr := (F todd).2.2.2.2
def L2 (todd : Bool) := lvl2 (F todd).1 (F todd).2.1 (F todd).2.2.1 (1 + A) todd

theorem stmt_unfold (u : Expr → Expr → Expr → Expr → Expr × Expr × Expr) (todd : Bool) (k : Nat) :
    stmt u todd k =
      ((u (1 + A) (1 + B) (1 + C) (formsW todd)).1 -
          (pieceOfIndex (-(u (1 + A) (1 + B) (1 + C) (formsW todd)).2.1) (-(u (1 + A) (1 + B) (1 + C) (formsW todd)).2.2)
            (L2 todd).1 (L2 todd).2.1 (L2 todd).2.2.1 (L2 todd).2.2.2 k).1,
        formsG todd ++ (pieceOfIndex (-(u (1 + A) (1 + B) (1 + C) (formsW todd)).2.1)
            (-(u (1 + A) (1 + B) (1 + C) (formsW todd)).2.2) (L2 todd).1 (L2 todd).2.1 (L2 todd).2.2.1 (L2 todd).2.2.2 k).2) := by
  cases todd <;> rfl

/-! ## Caches -/

structure Cache where
  fW : Poly
  X2 : Poly
  Z2 : Poly
  P2 : Poly
  G : List Poly

/-- the cache equals the expansion of the hand transcription (for one parity) -/
def Cache.ok (c : Cache) (todd : Bool) : Prop :=
  (formsW todd).toPoly = c.fW ∧ (L2 todd).1.toPoly = c.X2 ∧ (L2 todd).2.1.toPoly = c.Z2 ∧
    (L2 todd).2.2.1.toPoly = c.P2 ∧ (formsG todd).map Expr.toPoly = c.G

def stmtFast (c : Cache) (d : UData) (todd : Bool) (k : Nat) : Expr × List Expr :=
  let U := uOf d (1 + A) (1 + B) (1 + C) (atom c.fW)
  let PC := pieceOfIndex (-U.2.1) (-U.2.2) (atom c.X2) (atom c.Z2) (atom c.P2) (!todd) k
  (U.1 - PC.1, c.G.map atom ++ PC.2)

theorem piece_congr (x : Nat → ℝ) {d1 d2 X Z P d1' d2' X' Z' P' : Expr} (h1 : EqAt x d1 d1') (h2 : EqAt x d2 d2')
    (hX : EqAt x X X') (hZ : EqAt x Z Z') (hP : EqAt x P P') (par s1 s2 big : Bool) :
    EqAt x (piece d1 d2 X Z P par s1 s2 big).1 (piece d1' d2' X' Z' P' par s1 s2 big).1 ∧
      List.Forall₂ (EqAt x) (piece d1 d2 X Z P par s1 s2 big).2 (piece d1' d2' X' Z' P' par s1 s2 big).2 := by
  unfold EqAt at *
  cases par <;> cases s1 <;> cases s2 <;> cases big <;>
    simp [piece, sgn, h1, h2, hX, hZ, hP, EqAt]

theorem forall2_map_atom (x : Nat → ℝ) : ∀ (G : List Expr), List.Forall₂ (EqAt x) G ((G.map Expr.toPoly).map atom)
  | [] => List.Forall₂.nil
  | g :: G => List.Forall₂.cons (by simp [EqAt, Expr.eval_toPoly]) (forall2_map_atom x G)

theorem forall2_append {R : Expr → Expr → Prop} : ∀ {a b c d : List Expr}, List.Forall₂ R a b → List.Forall₂ R c d →
    List.Forall₂ R (a ++ c) (b ++ d)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 h2, h => .cons h1 (forall2_append h2 h)

/-- **Connection.** Under `Cache.ok`, the cached statement has the same target value and pointwise equal
hypotheses as the Phase 01 statement `stmt (uOf d)`. -/
theorem stmt_fast (c : Cache) (todd : Bool) (hc : c.ok todd) (d : UData) (k : Nat) (x : Nat → ℝ) :
    EqAt x (stmt (uOf d) todd k).1 (stmtFast c d todd k).1 ∧
      List.Forall₂ (EqAt x) (stmt (uOf d) todd k).2 (stmtFast c d todd k).2 := by
  obtain ⟨hW, hX, hZ, hP, hG⟩ := hc
  have hargs : List.Forall₂ (EqAt x) [1 + A, 1 + B, 1 + C, formsW todd] [1 + A, 1 + B, 1 + C, atom c.fW] := by
    refine .cons rfl (.cons rfl (.cons rfl (.cons ?_ .nil)))
    show _ = (atom c.fW).eval x; rw [Expr.eval_atom, ← hW, Expr.eval_toPoly]
  have hu : ∀ p, EqAt x (substP [1 + A, 1 + B, 1 + C, formsW todd] p) (substP [1 + A, 1 + B, 1 + C, atom c.fW] p) :=
    fun p => substP_congr x _ _ hargs p
  have hpar : (L2 todd).2.2.2 = !todd := by cases todd <;> rfl
  have hpc := piece_congr x (d1 := -(substP [1 + A, 1 + B, 1 + C, formsW todd] d.s1))
    (d1' := -(substP [1 + A, 1 + B, 1 + C, atom c.fW] d.s1))
    (d2 := -(substP [1 + A, 1 + B, 1 + C, formsW todd] d.s2)) (d2' := -(substP [1 + A, 1 + B, 1 + C, atom c.fW] d.s2))
    (X := (L2 todd).1) (X' := atom c.X2) (Z := (L2 todd).2.1) (Z' := atom c.Z2) (P := (L2 todd).2.2.1) (P' := atom c.P2)
    (by simp only [EqAt, Expr.eval_neg']; rw [hu d.s1]) (by simp only [EqAt, Expr.eval_neg']; rw [hu d.s2])
    (by show _ = (atom c.X2).eval x; rw [Expr.eval_atom, ← hX, Expr.eval_toPoly]) (by show _ = (atom c.Z2).eval x; rw [Expr.eval_atom, ← hZ, Expr.eval_toPoly])
    (by show _ = (atom c.P2).eval x; rw [Expr.eval_atom, ← hP, Expr.eval_toPoly]) (!todd) (k / 4 == 0) ((k / 2) % 2 == 0) (k % 2 == 1)
  rw [stmt_unfold, hpar]
  refine ⟨?_, ?_⟩
  · simp only [EqAt, stmtFast, uOf, pieceOfIndex, Expr.eval_sub'] at hpc ⊢
    rw [hu d.sf, hpc.1]
  · simp only [stmtFast, uOf, pieceOfIndex] at hpc ⊢
    rw [← hG]
    exact forall2_append (forall2_map_atom x _) hpc.2

/-! ## Soundness of the cached certificates -/

theorem forall2_nonneg (x : Nat → ℝ) {l l' : List Expr} (h : List.Forall₂ (EqAt x) l l')
    (hl : ∀ g ∈ l, 0 ≤ g.eval x) : ∀ g ∈ l', 0 ≤ g.eval x := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · rw [← hab]; exact hl _ (List.mem_cons_self ..)
    · exact ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) g hg

def certFast (c : Cache) (d : UData) (todd : Bool) (k : Nat) (den : Nat) (mult : List (Nat × Nat × Mono)) : Cert :=
  { target := (stmtFast c d todd k).1, base := (stmtFast c d todd k).2, den := den, mult := mult }

/-- A strict cached certificate proves the Phase 01 statement for that U part, parity and piece. -/
theorem fast_C1 (c : Cache) (todd : Bool) (hc : c.ok todd) (d : UData) (k den : Nat) (mult : List (Nat × Nat × Mono))
    (h : (certFast c d todd k den mult).checkStrict 7 = true) (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hB : ∀ g ∈ (stmt (uOf d) todd k).2, 0 ≤ g.eval x) : 0 ≤ (stmt (uOf d) todd k).1.eval x := by
  obtain ⟨h1, h2⟩ := stmt_fast c todd hc d k x
  have := Cert.sound_strict 7 _ h x hx (forall2_nonneg x h2 hB)
  rw [show (stmt (uOf d) todd k).1.eval x = _ from h1]; exact this

/-! ## The crude family -/

theorem piece_le (x : Nat → ℝ) (d1 d2 X Z P : Expr) (par s1 s2 big : Bool)
    (hX : 0 ≤ X.eval x) (hXZ : Z.eval x + 1 ≤ X.eval x) (hXP : P.eval x - 1 ≤ 2 * X.eval x)
    (hpc : ∀ g ∈ (piece d1 d2 X Z P par s1 s2 big).2, 0 ≤ g.eval x) :
    (piece d1 d2 X Z P par s1 s2 big).1.eval x ≤ X.eval x * (|d1.eval x| + |d2.eval x|) := by
  have a1 := le_abs_self (d1.eval x); have a2 := neg_abs_le (d1.eval x)
  have b1 := le_abs_self (d2.eval x); have b2 := neg_abs_le (d2.eval x)
  have c1 := abs_nonneg (d1.eval x); have c2 := abs_nonneg (d2.eval x)
  cases par <;> cases s1 <;> cases s2 <;> cases big <;>
    simp [piece, sgn] at hpc ⊢ <;>
    obtain ⟨p1, p2, p3⟩ := hpc <;>
    nlinarith [p1, p2, p3, hX, hXZ, hXP, a1, a2, b1, b2, c1, c2]

/-- facts about the cached X2, Z2, P2 needed by the crude family (checked once per parity) -/
def Cache.auxOK (c : Cache) : Bool :=
  allNonneg c.X2 && allNonneg (atom c.X2 - atom c.Z2 - 1).toPoly && allNonneg (2 * atom c.X2 - atom c.P2 + 1).toPoly


end EL.S88

/-! ## Phase 02, second level: the expansion of s_f cached per U part and parity -/

namespace EL.S88
open Expr

/-- the expansion of s_f for U part `d` under cache `c` (to be proved equal to a stored literal once) -/
def sfExp (c : Cache) (d : UData) : Poly := (uOf d (1 + A) (1 + B) (1 + C) (atom c.fW)).1.toPoly

def pcOf (c : Cache) (d : UData) (todd : Bool) (k : Nat) : Expr × List Expr :=
  pieceOfIndex (-(uOf d (1 + A) (1 + B) (1 + C) (atom c.fW)).2.1) (-(uOf d (1 + A) (1 + B) (1 + C) (atom c.fW)).2.2)
    (atom c.X2) (atom c.Z2) (atom c.P2) (!todd) k

theorem stmtFast_eq (c : Cache) (d : UData) (todd : Bool) (k : Nat) :
    stmtFast c d todd k = ((uOf d (1 + A) (1 + B) (1 + C) (atom c.fW)).1 - (pcOf c d todd k).1,
      c.G.map atom ++ (pcOf c d todd k).2) := rfl

def stmtFastS (c : Cache) (d : UData) (sfP : Poly) (todd : Bool) (k : Nat) : Expr × List Expr :=
  (atom sfP - (pcOf c d todd k).1, (stmtFast c d todd k).2)

def certFastS (c : Cache) (d : UData) (sfP : Poly) (todd : Bool) (k : Nat) (den : Nat)
    (mult : List (Nat × Nat × Mono)) : Cert :=
  { target := (stmtFastS c d sfP todd k).1, base := (stmtFastS c d sfP todd k).2, den := den, mult := mult }

theorem fast_C1S (c : Cache) (todd : Bool) (hc : c.ok todd) (d : UData) (sfP : Poly) (hsf : sfExp c d = sfP)
    (k den : Nat) (mult : List (Nat × Nat × Mono)) (h : (certFastS c d sfP todd k den mult).checkStrict 7 = true)
    (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) (hB : ∀ g ∈ (stmt (uOf d) todd k).2, 0 ≤ g.eval x) :
    0 ≤ (stmt (uOf d) todd k).1.eval x := by
  obtain ⟨h1, h2⟩ := stmt_fast c todd hc d k x
  have := Cert.sound_strict 7 _ h x hx (forall2_nonneg x h2 hB)
  have e : (atom sfP).eval x = (uOf d (1 + A) (1 + B) (1 + C) (atom c.fW)).1.eval x := by
    rw [← hsf, sfExp, Expr.eval_atom, Expr.eval_toPoly]
  simp only [certFastS, stmtFastS, Expr.eval_sub', e] at this
  rw [show (stmt (uOf d) todd k).1.eval x = _ from h1, stmtFast_eq, Expr.eval_sub']; exact this

/-- membership in the crude family: s_f - X2 (|s_1| + |s_2|) has nonnegative coefficients, with |s| the
polynomial of absolute coefficients (one test per parity instead of 8 piece certificates); s_f cached -/
def crudeOKS (c : Cache) (d : UData) (sfP : Poly) : Bool :=
  let U := uOf d (1 + A) (1 + B) (1 + C) (atom c.fW)
  allNonneg (atom sfP - atom c.X2 * (atom (absPoly U.2.1.toPoly) + atom (absPoly U.2.2.toPoly))).toPoly

theorem crudeOKS_iff (c : Cache) (d : UData) (sfP : Poly) (hsf : sfExp c d = sfP) (x : Nat → ℝ)
    (h : crudeOKS c d sfP = true) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ (uOf d (1 + A) (1 + B) (1 + C) (atom c.fW)).1.eval x - Poly.eval x c.X2 *
      (Poly.eval x (absPoly (uOf d (1 + A) (1 + B) (1 + C) (atom c.fW)).2.1.toPoly) +
        Poly.eval x (absPoly (uOf d (1 + A) (1 + B) (1 + C) (atom c.fW)).2.2.toPoly)) := by
  have := Poly.eval_nonneg x hx _ h
  simp only [Expr.eval_toPoly, Expr.eval_sub', Expr.eval_add', Expr.eval_mul', Expr.eval_atom] at this
  rwa [← hsf, sfExp, Expr.eval_toPoly] at this

/-- **Crude family lemma.** For every U part `d` that passes `crudeOKS` (with its s_f expansion proved), condition (C1) holds in every piece. -/
theorem crude_family (c : Cache) (todd : Bool) (hc : c.ok todd) (haux : c.auxOK = true) (d : UData)
    (sfP : Poly) (hsf : sfExp c d = sfP) (hd : crudeOKS c d sfP = true) (k : Nat) (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hB : ∀ g ∈ (stmt (uOf d) todd k).2, 0 ≤ g.eval x) : 0 ≤ (stmt (uOf d) todd k).1.eval x := by
  obtain ⟨h1, h2⟩ := stmt_fast c todd hc d k x
  have hB' := forall2_nonneg x h2 hB
  rw [show (stmt (uOf d) todd k).1.eval x = _ from h1]
  simp only [Cache.auxOK, Bool.and_eq_true] at haux
  have hX := Poly.eval_nonneg x hx _ haux.1.1
  have hXZ := Poly.eval_nonneg x hx _ haux.1.2
  have hXP := Poly.eval_nonneg x hx _ haux.2
  simp only [Expr.eval_toPoly, Expr.eval_sub', Expr.eval_add', Expr.eval_mul', Expr.eval_atom, Expr.eval_ofNat, Nat.cast_one, Nat.cast_ofNat] at hXZ hXP
  have hcr := crudeOKS_iff c d sfP hsf x hd hx
  set U := uOf d (1 + A) (1 + B) (1 + C) (atom c.fW)
  have hpcs : ∀ g ∈ (pieceOfIndex (-U.2.1) (-U.2.2) (atom c.X2) (atom c.Z2) (atom c.P2) (!todd) k).2, 0 ≤ g.eval x :=
    fun g hg => hB' g (List.mem_append_right _ hg)
  have hle := piece_le x (-U.2.1) (-U.2.2) (atom c.X2) (atom c.Z2) (atom c.P2) (!todd) _ _ _
    (by simpa using hX) (by simp; linarith) (by simp; linarith) hpcs
  have e1 := Poly.abs_eval_le x hx U.2.1.toPoly
  have e2 := Poly.abs_eval_le x hx U.2.2.toPoly
  rw [Expr.eval_toPoly] at e1 e2
  simp only [stmtFast, Expr.eval_sub']
  simp only [Expr.eval_neg', abs_neg, Expr.eval_atom] at hle
  have : Poly.eval x c.X2 * (|U.2.1.eval x| + |U.2.2.eval x|) ≤
      Poly.eval x c.X2 * (Poly.eval x (absPoly U.2.1.toPoly) + Poly.eval x (absPoly U.2.2.toPoly)) :=
    mul_le_mul_of_nonneg_left (by linarith) hX
  change 0 ≤ U.1.eval x - (pieceOfIndex (-U.2.1) (-U.2.2) (atom c.X2) (atom c.Z2) (atom c.P2) (!todd) k).1.eval x
  unfold pieceOfIndex at hpcs ⊢
  linarith

end EL.S88
