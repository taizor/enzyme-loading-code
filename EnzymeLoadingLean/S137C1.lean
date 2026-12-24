/-
  Phase 33: the condition (C1) at the cut L - 1 (Proposition S137, the U parts of the level-1 last generators).

  * `L3 todd`: (X, Z, Π, parity) at the cut L - 1 = m + 2: `lvl2` applied twice (lib/cut1.py of v2.31, `levels`).
  * `stmt1 u todd k`: the statement of piece k at the cut L - 1 (target s_f - bnd_k at (X_{m+2}, Z_{m+2}, Π_{m+2}),
    hypotheses G ++ piece constraints); it is `EL.S91U.stmt3` with the prefix quantities of the cut L - 1.
  * `actual_C1_1`, `C1p_of_stmt1`: if the 16 statements hold on the region, then (C1) holds at the cut m + 2:
    s_f + y·s ≥ 0 for every U ratio y of `Horig n W (m + 2)`.
  * `certsOK1`: the check of 16 certificates (the forms expanded once per parity, as in `EL.S91U.certsOK`).
-/
import EnzymeLoadingLean.S91C1

namespace EL.S137C
open EL EL.S88 EL.S64 EL.Support EL.Path EL.Cones EL.Deriv EL.Expr EL.S91U

/-- (X, Z, Π, parity) at the cut L - 1 -/
def L3 (todd : Bool) := lvl2 (L2 todd).2.2.1 (L2 todd).1 (L2 todd).2.1 (1 + B) (L2 todd).2.2.2

theorem L3_parity (todd : Bool) : (L3 todd).2.2.2 = todd := by
  cases todd <;> simp [L3, L2, lvl2]

theorem cut_lvl3 (n : ℕ → ℝ) (m : ℕ) (W : ℝ) (todd : Bool) (htodd : todd = decide (Odd m)) :
    (L3 todd).1.eval (regionPt n m W) = XT n (m + 2) ∧ (L3 todd).2.1.eval (regionPt n m W) = ZT n (m + 2) ∧
      (L3 todd).2.2.1.eval (regionPt n m W) = PiT n (m + 2) := by
  obtain ⟨-, eB, -, -, -, -, -⟩ := eval_base n m W
  obtain ⟨eX, eZ, eP⟩ := cut_lvl2 n m W todd htodd
  have ep : (L2 todd).2.2.2 = decide (Odd (m + 1)) := by rw [htodd]; exact L2_parity m
  have hL : L3 todd = lvl2 (L2 todd).2.2.1 (L2 todd).1 (L2 todd).2.1 (1 + B) (decide (Odd (m + 1))) := by
    rw [L3, ep]
  rw [hL]
  rcases Nat.even_or_odd (m + 1) with h | h
  · have h1 : ¬ Odd (m + 1) := Nat.not_odd_iff_even.2 h
    have h2 : Odd (m + 1 + 1) := h.add_one
    have h3 : ¬ Even (m + 1 + 1) := Nat.not_even_iff_odd.2 h2
    simp only [lvl2, h1, decide_false, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, Expr.eval_add',
      Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one, eB, eX, eZ, eP, XT_succ, ZT_succ, PiT_succ, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> first | rfl | ring | simp
  · have h2 : Even (m + 1 + 1) := h.add_one
    have h3 : ¬ Odd (m + 1 + 1) := Nat.not_odd_iff_even.2 h2
    simp only [lvl2, h, decide_true, ite_true, Bool.not_true, ite_false, Expr.eval_add',
      Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one, Nat.cast_zero, eB, eX, eZ, eP, XT_succ, ZT_succ, PiT_succ, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> first | rfl | ring | simp

/-- the statement of piece k, parity todd, at the cut L - 1 -/
def stmt1 (u : Expr → Expr → Expr → Expr → Expr × Expr × Expr) (todd : Bool) (k : Nat) : Expr × List Expr :=
  ((u (1 + A) (1 + B) (1 + C) (formsW todd)).1 -
      (pieceOfIndex (-(u (1 + A) (1 + B) (1 + C) (formsW todd)).2.1) (-(u (1 + A) (1 + B) (1 + C) (formsW todd)).2.2)
        (L3 todd).1 (L3 todd).2.1 (L3 todd).2.2.1 todd k).1,
    formsG todd ++ (pieceOfIndex (-(u (1 + A) (1 + B) (1 + C) (formsW todd)).2.1)
        (-(u (1 + A) (1 + B) (1 + C) (formsW todd)).2.2) (L3 todd).1 (L3 todd).2.1 (L3 todd).2.2.1 todd k).2)

/-- **the actual (C1) at the cut L - 1** -/
theorem actual_C1_1 (u : Expr → Expr → Expr → Expr → Expr × Expr × Expr)
    (hC1 : ∀ todd, ∀ k < 8, ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (∀ g ∈ (stmt1 u todd k).2, 0 ≤ g.eval x) →
      0 ≤ (stmt1 u todd k).1.eval x)
    (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    0 ≤ (u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).1.eval (regionPt n m W) -
      hT n (m + 2) (-(u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.1.eval (regionPt n m W),
        -(u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.2.eval (regionPt n m W)) := by
  set todd := decide (Odd m) with htodd
  set x := regionPt n m W
  obtain ⟨hx, hG⟩ := region_and_G_all n m hn W hW
  set U := u (1 + A) (1 + B) (1 + C) (formsW todd)
  obtain ⟨k, hk, hpc⟩ := piece_cover (-U.2.1) (-U.2.2) (L3 todd).1 (L3 todd).2.1 (L3 todd).2.2.1 todd x
  have hB : ∀ g ∈ (stmt1 u todd k).2, 0 ≤ g.eval x := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hG g hg
    · exact hpc g hg
  have hS := hC1 todd k hk x hx hB
  obtain ⟨eX, eZ, eP⟩ := cut_lvl3 n m W todd htodd
  simp only [stmt1, pieceOfIndex] at hS hB
  obtain ⟨eb, ec⟩ := piece_eval (-U.2.1) (-U.2.2) (L3 todd).1 (L3 todd).2.1 (L3 todd).2.2.1 todd
    (k / 4 == 0) ((k / 2) % 2 == 0) (k % 2 == 1) x
  have epar : todd = decide (Odd (m + 2)) := by
    rw [htodd]; congr 1; exact propext (by simp [Nat.odd_add])
  rw [Expr.eval_sub', eb, eX, eZ, eP] at hS
  have hc : ∀ c ∈ pieceCons ((-U.2.1).eval x) ((-U.2.2).eval x) (k / 4 == 0) ((k / 2) % 2 == 0) (k % 2 == 1),
      0 ≤ c := by
    rw [← ec]; intro c hc'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc'
    exact hB g (List.mem_append_right _ hg)
  have hb := piece_bound n hn (m + 2) _ _ _ _ _ hc
  rw [← epar] at hb
  simp only [Expr.eval_neg'] at hb hS
  linarith

/-- **(C1) of a U part from its 16 statements at the cut L - 1**, at (a, b, c) = (n_{m+1}, n_{m+2}, n_{m+3}) -/
theorem C1p_of_stmt1 (d : UData)
    (hC1 : ∀ todd, ∀ k < 8, ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (∀ g ∈ (stmt1 (uOf d) todd k).2, 0 ≤ g.eval x) →
      0 ≤ (stmt1 (uOf d) todd k).1.eval x)
    (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    C1p n W (m + 2) (Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) d.sf)
      (Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) d.s1)
      (Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) d.s2) := by
  intro y hy
  have hC' := actual_C1_1 (uOf d) hC1 n hn m W hW
  simp only [EL.S88.uOf, EL.U44.substP_eval, EL.U44.args_eval] at hC'
  have hv : EL.U44.v4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W = val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W := by
    funext i; simp only [EL.U44.v4, val4]
  rw [hv] at hC'
  have hle := le_h (Horig n W (m + 2)) (by rw [Horig_eq]; exact Ht_ne n _)
    (-Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) d.s1,
     -Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) d.s2) y hy
  rw [EL.U44.h_eq_hT] at hle
  unfold ip at hle
  simp only at hle
  linarith

/-! ### the certificate check (the forms expanded once per parity) -/

/-- the cache of the cut L - 1: W, X, Z, Π at m + 2 and the constraints G -/
def c1c (todd : Bool) : Cache :=
  { fW := (if todd then cacheT else cacheF).fW, X2 := (L3 todd).1.toPoly, Z2 := (L3 todd).2.1.toPoly,
    P2 := (L3 todd).2.2.1.toPoly, G := (if todd then cacheT else cacheF).G }

theorem c1c_ok (todd : Bool) : (formsW todd).toPoly = (c1c todd).fW ∧ (formsG todd).map Expr.toPoly = (c1c todd).G := by
  have hc : (if todd then cacheT else cacheF).ok todd := by cases todd; exact cacheF_ok; exact cacheT_ok
  obtain ⟨hW, -, -, -, hG⟩ := hc
  exact ⟨hW, hG⟩

def stmtFast1 (d : UData) (todd : Bool) (k : Nat) : Expr × List Expr :=
  let U := uOf d (1 + A) (1 + B) (1 + C) (atom (c1c todd).fW)
  let PC := pieceOfIndex (-U.2.1) (-U.2.2) (atom (c1c todd).X2) (atom (c1c todd).Z2) (atom (c1c todd).P2) todd k
  (U.1 - PC.1, (c1c todd).G.map atom ++ PC.2)

theorem stmt_fast1 (todd : Bool) (d : UData) (k : Nat) (x : Nat → ℝ) :
    EqAt x (stmt1 (uOf d) todd k).1 (stmtFast1 d todd k).1 ∧
      List.Forall₂ (EqAt x) (stmt1 (uOf d) todd k).2 (stmtFast1 d todd k).2 := by
  obtain ⟨hW, hG⟩ := c1c_ok todd
  have hargs : List.Forall₂ (EqAt x) [1 + A, 1 + B, 1 + C, formsW todd] [1 + A, 1 + B, 1 + C, atom (c1c todd).fW] := by
    refine .cons rfl (.cons rfl (.cons rfl (.cons ?_ .nil)))
    show _ = (atom (c1c todd).fW).eval x; rw [Expr.eval_atom, ← hW, Expr.eval_toPoly]
  have hu : ∀ p, EqAt x (substP [1 + A, 1 + B, 1 + C, formsW todd] p)
      (substP [1 + A, 1 + B, 1 + C, atom (c1c todd).fW] p) := fun p => substP_congr x _ _ hargs p
  have hpc := piece_congr x (d1 := -(substP [1 + A, 1 + B, 1 + C, formsW todd] d.s1))
    (d1' := -(substP [1 + A, 1 + B, 1 + C, atom (c1c todd).fW] d.s1))
    (d2 := -(substP [1 + A, 1 + B, 1 + C, formsW todd] d.s2))
    (d2' := -(substP [1 + A, 1 + B, 1 + C, atom (c1c todd).fW] d.s2))
    (X := (L3 todd).1) (X' := atom (c1c todd).X2) (Z := (L3 todd).2.1) (Z' := atom (c1c todd).Z2)
    (P := (L3 todd).2.2.1) (P' := atom (c1c todd).P2)
    (by simp only [EqAt, Expr.eval_neg']; rw [hu d.s1]) (by simp only [EqAt, Expr.eval_neg']; rw [hu d.s2])
    (by show _ = (atom (c1c todd).X2).eval x; rw [Expr.eval_atom]; exact (Expr.eval_toPoly ..).symm)
    (by show _ = (atom (c1c todd).Z2).eval x; rw [Expr.eval_atom]; exact (Expr.eval_toPoly ..).symm)
    (by show _ = (atom (c1c todd).P2).eval x; rw [Expr.eval_atom]; exact (Expr.eval_toPoly ..).symm)
    todd (k / 4 == 0) ((k / 2) % 2 == 0) (k % 2 == 1)
  refine ⟨?_, ?_⟩
  · simp only [EqAt, stmt1, stmtFast1, uOf, pieceOfIndex, Expr.eval_sub'] at hpc ⊢
    rw [hu d.sf, hpc.1]
  · simp only [stmt1, stmtFast1, uOf, pieceOfIndex] at hpc ⊢
    rw [← hG]
    exact forall2_append (forall2_map_atom x _) hpc.2

def certOf1 (d : UData) (todd : Bool) (k : Nat) (q : Nat × List (Nat × Nat × Mono)) : Cert :=
  { target := (stmtFast1 d todd k).1, base := (stmtFast1 d todd k).2, den := q.1, mult := q.2 }

/-- the 16 certificates of a U vector at the cut L - 1 (list index 8 * [todd] + k) -/
def certsOK1 (d : UData) (cs : List (Nat × List (Nat × Nat × Mono))) : Bool :=
  (List.range 2).all (fun t => (List.range 8).all (fun k =>
    (certOf1 d (t == 1) k (cs.getD (8 * t + k) (1, []))).checkStrict 7))

theorem stmt_of_certs1 (d : UData) (cs : List (Nat × List (Nat × Nat × Mono))) (h : certsOK1 d cs = true) :
    ∀ todd, ∀ k < 8, ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (∀ g ∈ (stmt1 (uOf d) todd k).2, 0 ≤ g.eval x) →
      0 ≤ (stmt1 (uOf d) todd k).1.eval x := by
  intro todd k hk x hx hB
  simp only [certsOK1, List.all_eq_true, List.mem_range] at h
  have h' := h (if todd then 1 else 0) (by cases todd <;> simp) k hk
  have e : ((if todd then 1 else 0) == 1) = todd := by cases todd <;> rfl
  rw [e] at h'
  obtain ⟨h1, h2⟩ := stmt_fast1 todd d k x
  have := Cert.sound_strict 7 _ h' x hx (forall2_nonneg x h2 hB)
  rw [show (stmt1 (uOf d) todd k).1.eval x = _ from h1]; exact this

/-- (C1) at the cut L - 1 of a U vector with 16 checked certificates -/
theorem C1p_of_certs1 (d : UData) (cs : List (Nat × List (Nat × Nat × Mono))) (h : certsOK1 d cs = true)
    (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    C1p n W (m + 2) (Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) d.sf)
      (Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) d.s1)
      (Poly.eval (val4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) d.s2) :=
  C1p_of_stmt1 d (stmt_of_certs1 d cs h) n hn m W hW

end EL.S137C
