/-
  Phase 28: the condition (C1) at the cut L - 3 for the U parts of the class that rises at L - 2.

  * `stmt3 u todd k`: the statement of piece k and parity todd of a U part u(a, b, c, W) at the cut L - 3: target
    s_f - bnd_k with the piece bound of `EL.S88.piece` at (X', Z', Π') (cut L - 3, parity of L - 3), hypotheses
    G ++ piece constraints.  It is `EL.S88.stmt` without the step `lvl2` to the cut L - 2 (lib/uparts.py of v2.31 at
    the cut T = L - 3, verify_uparts.py).
  * `actual_C1_3`: if all 16 statements hold on the region, then s_f - h_{L-3}(-s_U) ≥ 0 on every actual path with
    T = m + 4 ≥ 4 and W ≥ W* (`EL.S64.piece_bound` at the cut m, `EL.Path.cut_m`).
  * `C1p n W m v`: (C1) of a real U vector v = (s_f, s₁, s₂) at the cut m: s_f + y₁ s₁ + y₂ s₂ ≥ 0 for every U ratio y
    of `Horig n W m`.  It is a family of linear inequalities, so it is kept by nonnegative combinations (`C1p_comb`)
    and by the mirror (`C1p_mirror`).
  * `C1p_of_certs`: (C1) of a U part with 16 checked certificates, at (a, b, c) = (n_{m+1}, n_{m+2}, n_{m+3}).
-/
import EnzymeLoadingLean.ActualC1
import EnzymeLoadingLean.UAlign
import EnzymeLoadingLean.S91UBaseData
import EnzymeLoadingLean.S88Cache

namespace EL.S91U
open EL EL.S88 EL.S64 EL.Support EL.Path EL.Cones EL.Deriv Expr

/-- the statement of piece k, parity todd, at the cut L - 3 -/
def stmt3 (u : Expr → Expr → Expr → Expr → Expr × Expr × Expr) (todd : Bool) (k : Nat) : Expr × List Expr :=
  ((u (1 + A) (1 + B) (1 + C) (formsW todd)).1 -
      (pieceOfIndex (-(u (1 + A) (1 + B) (1 + C) (formsW todd)).2.1) (-(u (1 + A) (1 + B) (1 + C) (formsW todd)).2.2)
        (F todd).2.1 (F todd).2.2.1 (F todd).1 todd k).1,
    formsG todd ++ (pieceOfIndex (-(u (1 + A) (1 + B) (1 + C) (formsW todd)).2.1)
        (-(u (1 + A) (1 + B) (1 + C) (formsW todd)).2.2) (F todd).2.1 (F todd).2.2.1 (F todd).1 todd k).2)

/-- **the actual (C1) at the cut L - 3** -/
theorem actual_C1_3 (u : Expr → Expr → Expr → Expr → Expr × Expr × Expr)
    (hC1 : ∀ todd, ∀ k < 8, ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (∀ g ∈ (stmt3 u todd k).2, 0 ≤ g.eval x) →
      0 ≤ (stmt3 u todd k).1.eval x)
    (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    0 ≤ (u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).1.eval (regionPt n m W) -
      hT n m (-(u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.1.eval (regionPt n m W),
        -(u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.2.eval (regionPt n m W)) := by
  set todd := decide (Odd m) with htodd
  set x := regionPt n m W
  obtain ⟨hx, hG⟩ := region_and_G_all n m hn W hW
  set U := u (1 + A) (1 + B) (1 + C) (formsW todd)
  obtain ⟨k, hk, hpc⟩ := piece_cover (-U.2.1) (-U.2.2) (F todd).2.1 (F todd).2.2.1 (F todd).1 todd x
  have hB : ∀ g ∈ (stmt3 u todd k).2, 0 ≤ g.eval x := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hG g hg
    · exact hpc g hg
  have hS := hC1 todd k hk x hx hB
  obtain ⟨eP, eX, eZ⟩ := cut_m n m W
  simp only [stmt3, pieceOfIndex] at hS hB
  obtain ⟨eb, ec⟩ := piece_eval (-U.2.1) (-U.2.2) (F todd).2.1 (F todd).2.2.1 (F todd).1 todd
    (k / 4 == 0) ((k / 2) % 2 == 0) (k % 2 == 1) x
  rw [F_Pp, F_Xp, F_Zp] at eb ec
  simp only [F_Pp, F_Xp, F_Zp] at hS hB
  rw [Expr.eval_sub', eb, eX, eZ, eP] at hS
  have hc : ∀ c ∈ pieceCons ((-U.2.1).eval x) ((-U.2.2).eval x) (k / 4 == 0) ((k / 2) % 2 == 0) (k % 2 == 1),
      0 ≤ c := by
    rw [← ec]; intro c hc'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc'
    exact hB g (List.mem_append_right _ hg)
  have hb := piece_bound n hn m _ _ _ _ _ hc
  simp only [Expr.eval_neg'] at hb hS
  linarith

/-! ### (C1) of a real U vector -/

/-- (C1) of a real U vector at the cut m -/
def C1p (n : ℕ → ℝ) (W : ℝ) (m : ℕ) (v0 v1 v2 : ℝ) : Prop :=
  ∀ y ∈ Horig n W m, 0 ≤ v0 + y.1 * v1 + y.2 * v2

theorem C1p_comb (n : ℕ → ℝ) (W : ℝ) (m : ℕ) (l1 l2 : ℝ) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (a0 a1 a2 b0 b1 b2 : ℝ)
    (ha : C1p n W m a0 a1 a2) (hb : C1p n W m b0 b1 b2) :
    C1p n W m (l1 * a0 + l2 * b0) (l1 * a1 + l2 * b1) (l1 * a2 + l2 * b2) := by
  intro y hy
  have := mul_nonneg h1 (ha y hy); have := mul_nonneg h2 (hb y hy); nlinarith

theorem C1p_zero (n : ℕ → ℝ) (W : ℝ) (m : ℕ) : C1p n W m 0 0 0 := by intro y _; simp

theorem C1p_mirror (n : ℕ → ℝ) (W : ℝ) (m : ℕ) (v0 v1 v2 : ℝ) (h : C1p n W m v0 v1 v2) : C1p n W m v0 v2 v1 := by
  intro y hy
  have hy' : (y.2, y.1) ∈ Horig n W m := by rw [Horig_eq] at hy ⊢; exact Ht_mirror n _ y hy
  have := h _ hy'; simp only at this; linarith

/-- the valuation (a, b, c, W) of the U data -/
noncomputable def val4 (a b c W : ℝ) : Nat → ℝ := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else
  if i = 3 then W else 1

/-- **(C1) of a U part from its 16 statements** at (a, b, c) = (n_{m+1}, n_{m+2}, n_{m+3}) -/
theorem C1p_of_stmt (d : UData)
    (hC1 : ∀ todd, ∀ k < 8, ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (∀ g ∈ (stmt3 (uOf d) todd k).2, 0 ≤ g.eval x) →
      0 ≤ (stmt3 (uOf d) todd k).1.eval x)
    (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    C1p n W m (Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) d.sf)
      (Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) d.s1)
      (Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) d.s2) := by
  intro y hy
  have hC' := actual_C1_3 (uOf d) hC1 n hn m W hW
  simp only [EL.S88.uOf, EL.U44.substP_eval, EL.U44.args_eval] at hC'
  have hv : EL.U44.v4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W = val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W := by
    funext i; simp only [EL.U44.v4, val4]
  rw [hv] at hC'
  have hle := le_h (Horig n W m) (by rw [Horig_eq]; exact Ht_ne n _)
    (-Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) d.s1,
     -Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) d.s2) y hy
  rw [EL.U44.h_eq_hT] at hle
  unfold ip at hle
  simp only at hle
  linarith

/-! ### the certificate check (the forms expanded once per parity, as in `EL.S88.stmtFast`) -/

/-- the cache of the cut L - 3: W, X', Z', Π' and the constraints G -/
def c3 (todd : Bool) : Cache :=
  { fW := (if todd then cacheT else cacheF).fW, X2 := (PpE + S0).toPoly, Z2 := ZpE.toPoly, P2 := PpE.toPoly,
    G := (if todd then cacheT else cacheF).G }

theorem c3_ok (todd : Bool) : (formsW todd).toPoly = (c3 todd).fW ∧ (F todd).2.1.toPoly = (c3 todd).X2 ∧
    (F todd).2.2.1.toPoly = (c3 todd).Z2 ∧ (F todd).1.toPoly = (c3 todd).P2 ∧
    (formsG todd).map Expr.toPoly = (c3 todd).G := by
  have hc : (if todd then cacheT else cacheF).ok todd := by cases todd; exact cacheF_ok; exact cacheT_ok
  obtain ⟨hW, -, -, -, hG⟩ := hc
  exact ⟨hW, by rw [F_Xp]; rfl, by rw [F_Zp]; rfl, by rw [F_Pp]; rfl, hG⟩

def stmtFast3 (d : UData) (todd : Bool) (k : Nat) : Expr × List Expr :=
  let U := uOf d (1 + A) (1 + B) (1 + C) (atom (c3 todd).fW)
  let PC := pieceOfIndex (-U.2.1) (-U.2.2) (atom (c3 todd).X2) (atom (c3 todd).Z2) (atom (c3 todd).P2) todd k
  (U.1 - PC.1, (c3 todd).G.map atom ++ PC.2)

theorem stmt_fast3 (todd : Bool) (d : UData) (k : Nat) (x : Nat → ℝ) :
    EqAt x (stmt3 (uOf d) todd k).1 (stmtFast3 d todd k).1 ∧
      List.Forall₂ (EqAt x) (stmt3 (uOf d) todd k).2 (stmtFast3 d todd k).2 := by
  obtain ⟨hW, hX, hZ, hP, hG⟩ := c3_ok todd
  have hargs : List.Forall₂ (EqAt x) [1 + A, 1 + B, 1 + C, formsW todd] [1 + A, 1 + B, 1 + C, atom (c3 todd).fW] := by
    refine .cons rfl (.cons rfl (.cons rfl (.cons ?_ .nil)))
    show _ = (atom (c3 todd).fW).eval x; rw [Expr.eval_atom, ← hW, Expr.eval_toPoly]
  have hu : ∀ p, EqAt x (substP [1 + A, 1 + B, 1 + C, formsW todd] p)
      (substP [1 + A, 1 + B, 1 + C, atom (c3 todd).fW] p) := fun p => substP_congr x _ _ hargs p
  have hpc := piece_congr x (d1 := -(substP [1 + A, 1 + B, 1 + C, formsW todd] d.s1))
    (d1' := -(substP [1 + A, 1 + B, 1 + C, atom (c3 todd).fW] d.s1))
    (d2 := -(substP [1 + A, 1 + B, 1 + C, formsW todd] d.s2))
    (d2' := -(substP [1 + A, 1 + B, 1 + C, atom (c3 todd).fW] d.s2))
    (X := (F todd).2.1) (X' := atom (c3 todd).X2) (Z := (F todd).2.2.1) (Z' := atom (c3 todd).Z2)
    (P := (F todd).1) (P' := atom (c3 todd).P2)
    (by simp only [EqAt, Expr.eval_neg']; rw [hu d.s1]) (by simp only [EqAt, Expr.eval_neg']; rw [hu d.s2])
    (by show _ = (atom (c3 todd).X2).eval x; rw [Expr.eval_atom, ← hX, Expr.eval_toPoly])
    (by show _ = (atom (c3 todd).Z2).eval x; rw [Expr.eval_atom, ← hZ, Expr.eval_toPoly])
    (by show _ = (atom (c3 todd).P2).eval x; rw [Expr.eval_atom, ← hP, Expr.eval_toPoly])
    todd (k / 4 == 0) ((k / 2) % 2 == 0) (k % 2 == 1)
  refine ⟨?_, ?_⟩
  · simp only [EqAt, stmt3, stmtFast3, uOf, pieceOfIndex, Expr.eval_sub'] at hpc ⊢
    rw [hu d.sf, hpc.1]
  · simp only [stmt3, stmtFast3, uOf, pieceOfIndex] at hpc ⊢
    rw [← hG]
    exact forall2_append (forall2_map_atom x _) hpc.2

def certOf (d : UData) (todd : Bool) (k : Nat) (q : Nat × List (Nat × Nat × Mono)) : Cert :=
  { target := (stmtFast3 d todd k).1, base := (stmtFast3 d todd k).2, den := q.1, mult := q.2 }

/-- the 16 certificates of a U part (list index 8 * [todd] + k) -/
def certsOK (d : UData) (cs : List (Nat × List (Nat × Nat × Mono))) : Bool :=
  (List.range 2).all (fun t => (List.range 8).all (fun k =>
    (certOf d (t == 1) k (cs.getD (8 * t + k) (1, []))).checkStrict 7))

theorem stmt_of_certs (d : UData) (cs : List (Nat × List (Nat × Nat × Mono))) (h : certsOK d cs = true) :
    ∀ todd, ∀ k < 8, ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (∀ g ∈ (stmt3 (uOf d) todd k).2, 0 ≤ g.eval x) →
      0 ≤ (stmt3 (uOf d) todd k).1.eval x := by
  intro todd k hk x hx hB
  simp only [certsOK, List.all_eq_true, List.mem_range] at h
  have h' := h (if todd then 1 else 0) (by cases todd <;> simp) k hk
  have e : ((if todd then 1 else 0) == 1) = todd := by cases todd <;> rfl
  rw [e] at h'
  obtain ⟨h1, h2⟩ := stmt_fast3 todd d k x
  have := Cert.sound_strict 7 _ h' x hx (forall2_nonneg x h2 hB)
  rw [show (stmt3 (uOf d) todd k).1.eval x = _ from h1]; exact this

end EL.S91U
