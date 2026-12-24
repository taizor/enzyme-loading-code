/-
  Phase 34: the U part of the words that rise at tier 0 (Proposition S139, Step 1) as a (C1) condition on the sided
  body at the cut L - 1.

  * `InF n t Y`: Y lies in the sided body of the tier t (Y·u ≤ F_t(u) for every u).
  * `ratio_body`: a start ratio Y₀ in the body of the tier 0 and an affine map y ↦ G y + w with the sided invariant
    (`SInv`, Lemma S138 (b)) give G Y₀ + w in the body of the tier t; `kp_ratio`: the kp of KU / PU is then
    κ⊥·(G Y₀ + w).  So the U part of a word is t_U·Y with Y in the body: no ratio of the cut is formed.
  * `C1F n t v`: v₀ + v·Y ≥ 0 for every Y of the body.  Linear in v (`C1F_comb`), symmetric under the exchange of the
    two components (`C1F_mirror`, the body is symmetric).
  * Step 1 at the cut L - 1 without U-DIAG: the pieces `pieceNd` (one-sign bound M·X or M·(X - 1), lib/lev2.pieces_nd
    of v2.31), `Fs_le_nd`; the statements `stmtN` of a U vector in (n₀, c, W), `actual_N`, `C1F_of_certsN`.
-/
import EnzymeLoadingLean.S139Lev2
import EnzymeLoadingLean.S137C1

namespace EL.S139
open EL EL.S88 EL.S64 EL.Support EL.Path EL.Cones EL.Deriv EL.Expr EL.S91U EL.S137C

/-! ### the sided body -/

def InF (n : ℕ → ℝ) (t : ℕ) (Y : Row) : Prop := ∀ u, ip u Y ≤ Fs (decide (Odd t)) (XT n t) (ZT n t) u

theorem ratio_body (n : ℕ → ℝ) (t : ℕ) (G : ℝ) (w : Row) (hS : SInv n t G w) (Y0 : Row)
    (hY0 : ∀ u, ip u Y0 ≤ Fs false (n 0 + 1) (n 0) u) : InF n t (G • Y0 + w) := by
  intro u
  have h1 := hS u
  have hip : ip u (G • Y0 + w) = G * ip u Y0 + ip u w := by
    simp only [ip, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
  rw [hip]
  rcases le_or_gt 0 G with hG | hG
  · rw [if_pos hG, abs_of_nonneg hG] at h1
    have := mul_le_mul_of_nonneg_left (hY0 u) hG; linarith
  · rw [if_neg (not_le.2 hG), abs_of_neg hG] at h1
    have h2 := hY0 (-u)
    have e : ip (-u) Y0 = -ip u Y0 := by simp only [ip, Prod.fst_neg, Prod.snd_neg]; ring
    rw [e] at h2
    have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ -G); linarith

theorem kp_ratio (π0 π : ℕ → ℝ) (G : ℝ) (w : Row) (hA : Alive2 π0 π G w) (Y0 : Row) :
    (π0 12 = π0 11 * Y0.1 - π0 10 * Y0.2 → π 12 = π0 11 * (G • Y0 + w).1 - π0 10 * (G • Y0 + w).2) ∧
    (π0 15 = π0 14 * Y0.1 - π0 13 * Y0.2 → π 15 = π0 14 * (G • Y0 + w).1 - π0 13 * (G • Y0 + w).2) := by
  obtain ⟨-, -, -, -, a5, a6⟩ := hA
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact ⟨fun h => by rw [a5, h]; ring, fun h => by rw [a6, h]; ring⟩

/-- (C1) on the sided body of the tier t -/
def C1F (n : ℕ → ℝ) (t : ℕ) (v0 v1 v2 : ℝ) : Prop := ∀ Y, InF n t Y → 0 ≤ v0 + v1 * Y.1 + v2 * Y.2

theorem C1F_comb (n : ℕ → ℝ) (t : ℕ) (l1 l2 : ℝ) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (a0 a1 a2 b0 b1 b2 : ℝ)
    (ha : C1F n t a0 a1 a2) (hb : C1F n t b0 b1 b2) :
    C1F n t (l1 * a0 + l2 * b0) (l1 * a1 + l2 * b1) (l1 * a2 + l2 * b2) := by
  intro Y hY
  have := mul_nonneg h1 (ha Y hY); have := mul_nonneg h2 (hb Y hY); nlinarith

theorem FsE_swap (X Z : ℝ) (u : Row) : FsE X Z (u.2, u.1) = FsE X Z u := by
  obtain ⟨u1, u2⟩ := u
  simp only [FsE]
  rcases lt_trichotomy u1 0 with h1 | h1 | h1 <;> rcases lt_trichotomy u2 0 with h2 | h2 | h2 <;>
    (try subst h1) <;> (try subst h2) <;> (try simp only [le_refl, neg_zero, mul_zero, add_zero, zero_add]) <;>
    split_ifs <;> (try simp only [max_def]) <;> (try split_ifs) <;>
    first | rfl | (exfalso; linarith) | ring1 | (obtain rfl : u1 = u2 := (by linarith); rfl)

theorem InF_swap (n : ℕ → ℝ) (t : ℕ) (Y : Row) (h : InF n t Y) : InF n t (Y.2, Y.1) := by
  intro u
  have := h (u.2, u.1)
  have e1 : ip u (Y.2, Y.1) = ip (u.2, u.1) Y := by simp only [ip]; ring
  have e2 : Fs (decide (Odd t)) (XT n t) (ZT n t) (u.2, u.1) = Fs (decide (Odd t)) (XT n t) (ZT n t) u := by
    unfold Fs; split_ifs
    · have := FsE_swap (XT n t) (ZT n t) (-u)
      simp only [Prod.fst_neg, Prod.snd_neg] at this ⊢
      rw [show (-(u.2, u.1) : Row) = (-u.2, -u.1) from rfl]; exact this
    · exact FsE_swap _ _ u
  rw [e1, ← e2]; exact this

theorem C1F_mirror (n : ℕ → ℝ) (t : ℕ) (v0 v1 v2 : ℝ) (h : C1F n t v0 v1 v2) : C1F n t v0 v2 v1 := by
  intro Y hY
  have := h (Y.2, Y.1) (InF_swap n t Y hY)
  simp only at this; linarith

/-! ### the pieces without U-DIAG -/

/-- piece k of lib/lev2.pieces_nd: the bound F on the piece (one sign: M·X or M·(X - 1)) and the piece constraints -/
def pieceNd (d1 d2 Xp Zp : Expr) (par : Bool) (s1 s2 : Bool) (big : Bool) : Expr × List Expr :=
  let m1 := sgn s1 d1
  let m2 := sgn s2 d2
  let M := if big then m2 else m1
  let m := if big then m1 else m2
  let bnd :=
    if s1 != s2 then
      let cbPos := if big then s2 else s1
      let larger := if par then !cbPos else cbPos
      if larger then Xp * M + Zp * m else (Xp - 1) * M + (Zp + 1) * m
    else
      let larger := if par then !s1 else s1
      M * (if larger then Xp else Xp - 1)
  (bnd, [m1, m2, M - m])

def pieceNdOfIndex (d1 d2 Xp Zp : Expr) (par : Bool) (k : Nat) : Expr × List Expr :=
  pieceNd d1 d2 Xp Zp par (k / 4 == 0) ((k / 2) % 2 == 0) (k % 2 == 1)

noncomputable def pieceNdBnd (d1 d2 X Z : ℝ) (par s1 s2 big : Bool) : ℝ :=
  let m1 := if s1 then d1 else -d1
  let m2 := if s2 then d2 else -d2
  let M := if big then m2 else m1
  let m := if big then m1 else m2
  if s1 != s2 then
    (if (if par then !(if big then s2 else s1) else (if big then s2 else s1)) then X * M + Z * m
     else (X - 1) * M + (Z + 1) * m)
  else M * (if (if par then !s1 else s1) then X else X - 1)

theorem pieceNd_cons (d1 d2 Xp Zp Pp : Expr) (par : Bool) (k : Nat) :
    (pieceNdOfIndex d1 d2 Xp Zp par k).2 = (pieceOfIndex d1 d2 Xp Zp Pp par k).2 := by
  simp only [pieceNdOfIndex, pieceOfIndex, pieceNd, piece]

theorem pieceNd_eval (d1 d2 Xe Ze : Expr) (par s1 s2 big : Bool) (x : Nat → ℝ) :
    (pieceNd d1 d2 Xe Ze par s1 s2 big).1.eval x =
        pieceNdBnd (d1.eval x) (d2.eval x) (Xe.eval x) (Ze.eval x) par s1 s2 big ∧
      (pieceNd d1 d2 Xe Ze par s1 s2 big).2.map (Expr.eval x) = pieceCons (d1.eval x) (d2.eval x) s1 s2 big := by
  cases par <;> cases s1 <;> cases s2 <;> cases big <;> simp [pieceNd, pieceNdBnd, pieceCons, sgn]

/-- on its piece, the sided bound F is the bound of `pieceNd` -/
theorem Fs_le_nd (X Z d1 d2 : ℝ) (p s1 s2 big : Bool) (hZ : 1 ≤ Z) (hXZ : 1 ≤ X - Z)
    (hc : ∀ c ∈ pieceCons d1 d2 s1 s2 big, 0 ≤ c) : Fs p X Z (d1, d2) ≤ pieceNdBnd d1 d2 X Z p s1 s2 big := by
  have c1 := hc _ (List.mem_cons_self ..)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  cases s1 <;> cases s2 <;> cases big <;>
    simp only [pieceCons, Bool.false_eq_true, if_false, if_true, ite_true, ite_false] at c1 c2 c3 <;>
    simp only [pieceNdBnd, Fs, FsE] <;> cases p <;> simp <;> (try simp only [max_def]) <;> split_ifs <;>
    first | nlinarith | (obtain rfl : d1 = 0 := by linarith
                         simp at *; nlinarith) | (obtain rfl : d2 = 0 := by linarith
                                                  simp at *; nlinarith)

/-! ### the statements of a U vector in (n₀, c, W) at the cut L - 1 -/

/-- the U vector of a pair is a polynomial in (n₀, c, W): stored as a `UData` in (a, b, c, W) with a = n₀ and b = 1 (no b) -/
theorem args0_eval (n : ℕ → ℝ) (m : ℕ) (W : ℝ) :
    (fun i => ([1 + N0, 1, 1 + C, formsW (decide (Odd m))].getD i 1).eval (regionPt n m W)) =
      EL.U44.v4 (n 0) 1 (n (m + 3)) W := by
  obtain ⟨-, -, eC, eN, -, -, -⟩ := eval_base n m W
  funext i
  rcases i with _ | _ | _ | _ | i
  · simpa [EL.U44.v4] using eN
  · simp [EL.U44.v4, Expr.eval]
  · simpa [EL.U44.v4] using eC
  · simpa [EL.U44.v4] using EL.U44.formsW_eval n m W
  · simp [EL.U44.v4]

def U5 (d : UData) (todd : Bool) : Expr × Expr × Expr := uOf d (1 + N0) 1 (1 + C) (formsW todd)

/-- the statement of piece k, parity todd, at the cut L - 1, without U-DIAG -/
def stmtN (d : UData) (todd : Bool) (k : Nat) : Expr × List Expr :=
  ((U5 d todd).1 - (pieceNdOfIndex (-(U5 d todd).2.1) (-(U5 d todd).2.2) (L3 todd).1 (L3 todd).2.1 todd k).1,
    formsG todd ++ (pieceNdOfIndex (-(U5 d todd).2.1) (-(U5 d todd).2.2) (L3 todd).1 (L3 todd).2.1 todd k).2)

/-- **Step 1 at the cut L - 1**: the 16 statements give (C1) on the sided body of the tier m + 2 -/
theorem C1F_of_stmtN (d : UData)
    (hC1 : ∀ todd, ∀ k < 8, ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (∀ g ∈ (stmtN d todd k).2, 0 ≤ g.eval x) →
      0 ≤ (stmtN d todd k).1.eval x)
    (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    C1F n (m + 2) (Poly.eval (EL.U44.v4 (n 0) 1 (n (m + 3)) W) d.sf)
      (Poly.eval (EL.U44.v4 (n 0) 1 (n (m + 3)) W) d.s1)
      (Poly.eval (EL.U44.v4 (n 0) 1 (n (m + 3)) W) d.s2) := by
  set todd := decide (Odd m) with htodd
  set x := regionPt n m W
  obtain ⟨hx, hG⟩ := region_and_G_all n m hn W hW
  set U := U5 d todd
  obtain ⟨k, hk, hpc⟩ := piece_cover (-U.2.1) (-U.2.2) (L3 todd).1 (L3 todd).2.1 (L3 todd).2.2.1 todd x
  rw [← pieceNd_cons (Xp := (L3 todd).1) (Zp := (L3 todd).2.1)] at hpc
  have hB : ∀ g ∈ (stmtN d todd k).2, 0 ≤ g.eval x := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hG g hg
    · exact hpc g hg
  have hS := hC1 todd k hk x hx hB
  obtain ⟨eX, eZ, -⟩ := cut_lvl3 n m W todd htodd
  simp only [stmtN, pieceNdOfIndex] at hS hB
  obtain ⟨eb, ec⟩ := pieceNd_eval (-U.2.1) (-U.2.2) (L3 todd).1 (L3 todd).2.1 todd
    (k / 4 == 0) ((k / 2) % 2 == 0) (k % 2 == 1) x
  rw [Expr.eval_sub', eb, eX, eZ] at hS
  have hc : ∀ c ∈ pieceCons ((-U.2.1).eval x) ((-U.2.2).eval x) (k / 4 == 0) ((k / 2) % 2 == 0) (k % 2 == 1),
      0 ≤ c := by
    rw [← ec]; intro c hc'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc'
    exact hB g (List.mem_append_right _ hg)
  obtain ⟨hZ, hXZ⟩ := XZ_inv n hn (m + 2)
  have epar : todd = decide (Odd (m + 2)) := by
    rw [htodd]; congr 1; exact propext (by simp [Nat.odd_add])
  have hb := Fs_le_nd (XT n (m + 2)) (ZT n (m + 2)) _ _ todd _ _ _ hZ hXZ hc
  have hv : ∀ p : Poly, (substP [1 + N0, 1, 1 + C, formsW todd] p).eval x =
      Poly.eval (EL.U44.v4 (n 0) 1 (n (m + 3)) W) p := by
    intro p; rw [EL.U44.substP_eval, htodd, args0_eval]
  have e1 : U.1.eval x = Poly.eval (EL.U44.v4 (n 0) 1 (n (m + 3)) W) d.sf := hv d.sf
  have e2 : U.2.1.eval x = Poly.eval (EL.U44.v4 (n 0) 1 (n (m + 3)) W) d.s1 := hv d.s1
  have e3 : U.2.2.eval x = Poly.eval (EL.U44.v4 (n 0) 1 (n (m + 3)) W) d.s2 := hv d.s2
  simp only [Expr.eval_neg'] at hb hS
  rw [e1, e2, e3] at hS
  rw [e2, e3] at hb
  intro Y hY
  have hF := hY (-(Poly.eval (EL.U44.v4 (n 0) 1 (n (m + 3)) W) d.s1),
    -(Poly.eval (EL.U44.v4 (n 0) 1 (n (m + 3)) W) d.s2))
  rw [← epar] at hF
  simp only [ip] at hF
  nlinarith

/-! ### the certificate check (forms expanded once per parity) -/

def stmtFastN (d : UData) (todd : Bool) (k : Nat) : Expr × List Expr :=
  let U := uOf d (1 + N0) 1 (1 + C) (atom (c1c todd).fW)
  let PC := pieceNdOfIndex (-U.2.1) (-U.2.2) (atom (c1c todd).X2) (atom (c1c todd).Z2) todd k
  (U.1 - PC.1, (c1c todd).G.map atom ++ PC.2)

theorem pieceNd_congr (x : Nat → ℝ) {d1 d1' d2 d2' X X' Z Z' : Expr} (h1 : EqAt x d1 d1') (h2 : EqAt x d2 d2')
    (hX : EqAt x X X') (hZ : EqAt x Z Z') (par s1 s2 big : Bool) :
    EqAt x (pieceNd d1 d2 X Z par s1 s2 big).1 (pieceNd d1' d2' X' Z' par s1 s2 big).1 ∧
      List.Forall₂ (EqAt x) (pieceNd d1 d2 X Z par s1 s2 big).2 (pieceNd d1' d2' X' Z' par s1 s2 big).2 := by
  unfold EqAt at *
  obtain ⟨e1, c1⟩ := pieceNd_eval d1 d2 X Z par s1 s2 big x
  obtain ⟨e2, c2⟩ := pieceNd_eval d1' d2' X' Z' par s1 s2 big x
  refine ⟨by rw [e1, e2, h1, h2, hX, hZ], ?_⟩
  rw [h1, h2] at c1
  have hc := c1.trans c2.symm
  simp only [pieceNd] at hc ⊢
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hc
  obtain ⟨q1, q2, q3, -⟩ := hc
  exact .cons q1 (.cons q2 (.cons q3 .nil))

theorem stmt_fastN (todd : Bool) (d : UData) (k : Nat) (x : Nat → ℝ) :
    EqAt x (stmtN d todd k).1 (stmtFastN d todd k).1 ∧
      List.Forall₂ (EqAt x) (stmtN d todd k).2 (stmtFastN d todd k).2 := by
  obtain ⟨hW, hG⟩ := c1c_ok todd
  have hargs : List.Forall₂ (EqAt x) [1 + N0, 1, 1 + C, formsW todd]
      [1 + N0, 1, 1 + C, atom (c1c todd).fW] := by
    refine .cons rfl (.cons rfl (.cons rfl (.cons ?_ .nil)))
    show _ = (atom (c1c todd).fW).eval x; rw [Expr.eval_atom, ← hW, Expr.eval_toPoly]
  have hu : ∀ p, EqAt x (substP [1 + N0, 1, 1 + C, formsW todd] p)
      (substP [1 + N0, 1, 1 + C, atom (c1c todd).fW] p) := fun p => substP_congr x _ _ hargs p
  have hpc := pieceNd_congr x (d1 := -(substP [1 + N0, 1, 1 + C, formsW todd] d.s1))
    (d1' := -(substP [1 + N0, 1, 1 + C, atom (c1c todd).fW] d.s1))
    (d2 := -(substP [1 + N0, 1, 1 + C, formsW todd] d.s2))
    (d2' := -(substP [1 + N0, 1, 1 + C, atom (c1c todd).fW] d.s2))
    (X := (L3 todd).1) (X' := atom (c1c todd).X2) (Z := (L3 todd).2.1) (Z' := atom (c1c todd).Z2)
    (by simp only [EqAt, Expr.eval_neg']; rw [hu d.s1]) (by simp only [EqAt, Expr.eval_neg']; rw [hu d.s2])
    (by show _ = (atom (c1c todd).X2).eval x; rw [Expr.eval_atom]; exact (Expr.eval_toPoly ..).symm)
    (by show _ = (atom (c1c todd).Z2).eval x; rw [Expr.eval_atom]; exact (Expr.eval_toPoly ..).symm)
    todd (k / 4 == 0) ((k / 2) % 2 == 0) (k % 2 == 1)
  refine ⟨?_, ?_⟩
  · simp only [EqAt, stmtN, stmtFastN, U5, uOf, pieceNdOfIndex, Expr.eval_sub'] at hpc ⊢
    rw [hu d.sf, hpc.1]
  · simp only [stmtN, stmtFastN, U5, uOf, pieceNdOfIndex] at hpc ⊢
    rw [← hG]
    exact forall2_append (forall2_map_atom x _) hpc.2

def certOfN (d : UData) (todd : Bool) (k : Nat) (q : Nat × List (Nat × Nat × Mono)) : Cert :=
  { target := (stmtFastN d todd k).1, base := (stmtFastN d todd k).2, den := q.1, mult := q.2 }

/-- the 16 certificates of a U vector (list index 8 * [todd] + k) -/
def certsOKN (d : UData) (cs : List (Nat × List (Nat × Nat × Mono))) : Bool :=
  (List.range 2).all (fun t => (List.range 8).all (fun k =>
    (certOfN d (t == 1) k (cs.getD (8 * t + k) (1, []))).checkStrict 7))

theorem C1F_of_certsN (d : UData) (cs : List (Nat × List (Nat × Nat × Mono))) (h : certsOKN d cs = true)
    (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    C1F n (m + 2) (Poly.eval (EL.U44.v4 (n 0) 1 (n (m + 3)) W) d.sf)
      (Poly.eval (EL.U44.v4 (n 0) 1 (n (m + 3)) W) d.s1)
      (Poly.eval (EL.U44.v4 (n 0) 1 (n (m + 3)) W) d.s2) := by
  refine C1F_of_stmtN d ?_ n hn m W hW
  intro todd k hk x hx hB
  simp only [certsOKN, List.all_eq_true, List.mem_range] at h
  have h' := h (if todd then 1 else 0) (by cases todd <;> simp) k hk
  have e : ((if todd then 1 else 0) == 1) = todd := by cases todd <;> rfl
  rw [e] at h'
  obtain ⟨h1, h2⟩ := stmt_fastN todd d k x
  have := Cert.sound_strict 7 _ h' x hx (forall2_nonneg x h2 hB)
  rw [show (stmtN d todd k).1.eval x = _ from h1]; exact this

end EL.S139
