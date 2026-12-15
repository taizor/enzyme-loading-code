/-
  Phase 09 (A5): the 44 certified U parts (U001 among them) in the 1,716 U classes, and their U terms.

  * `align44`: for each of the 44 entries, the generator pair of `EL.Tails.tailHints` is the pair (r, e) of the 4,752
    (riseL, lastL indices), its tail is nonzero, and its U class is the stored one; the 44 U classes are distinct
    (kernel).  Hints (r, e, u) untrusted.
  * `tailAt_eval`: the Poly tail of `EL.Tails` evaluates to the real tail (`realTail`) at (b, c, W).
  * `entry_U_vals`: the U part of an entry (polynomials in a, b, c, W) and the U part of its U class (packed
    polynomials in b, c, W) agree at every (b, c, W) (BATCH44-U-ALIGNMENT).
  * `formsW_eval`, `uOf_eval`: the region expressions of Phases 02-06 evaluated at the region point of an actual path
    are the U part at (n_{L-2}, n_{L-1}, n_L, W) (both parities).
  * `C1U_44`: on every actual path with W ≥ W* (T = m + 4 ≥ 4), the U class of each entry satisfies (C1) against every
    U ratio of `Horig` at the cut: s_f + s₁ y₁ + s₂ y₂ ≥ s_f - h(-s_U) ≥ 0 (BATCH44-U-CONTRIBUTION); with S82 this
    is the nonnegativity of the U term of every word of the class whose tail has one of these U parts.
-/
import EnzymeLoadingLean.S82
import EnzymeLoadingLean.Level3a

instance : Inhabited EL.S88.UData := ⟨⟨[], [], []⟩⟩
deriving instance Inhabited for EL.S88.Batch.UEntry

namespace EL.U44
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.PrefixKP EL.Tails EL.Cone EL.Path EL.Support EL.S82

/-! ### the 44 in the U classes -/

/-- (r, e, U class) of the 44 entries (hint, untrusted) -/
def hint44 : List ((Nat × Nat) × Nat) := [((21, 2), 215), ((62, 18), 607), ((74, 23), 746), ((87, 11), 983),
  ((127, 11), 1564), ((12, 26), 142), ((26, 20), 278), ((112, 4), 1447), ((129, 21), 1584), ((36, 9), 346),
  ((4, 9), 65), ((114, 12), 1474), ((58, 25), 600), ((96, 26), 1123), ((28, 19), 291), ((20, 4), 204), ((24, 17), 259),
  ((22, 7), 231), ((30, 21), 305), ((22, 2), 228), ((26, 21), 279), ((26, 17), 275), ((19, 7), 192), ((65, 18), 633),
  ((44, 12), 459), ((23, 2), 241), ((28, 17), 289), ((48, 17), 508), ((40, 2), 396), ((44, 8), 455), ((39, 0), 382),
  ((45, 0), 463), ((58, 10), 591), ((93, 12), 1074), ((42, 12), 433), ((129, 18), 1581), ((133, 18), 1632),
  ((82, 12), 871), ((111, 12), 1440), ((48, 19), 510), ((40, 13), 405), ((38, 3), 371), ((89, 24), 1019),
  ((65, 24), 638)]

def ok44 (q : (Nat × Nat) × (Nat × Nat) × Nat) : Bool :=
  decide (q.2.1.1 < 144) && decide (q.2.1.2 < 33) && riseL.getD q.2.1.1 0 == q.1.1 && lastL.getD q.2.1.2 0 == q.1.2 &&
    pc q.2.1.1 q.2.1.2 != 0 && gd TailData.uOfC (pc q.2.1.1 q.2.1.2 - 1) 0 == q.2.2 && q.2.2 != 0

theorem align44 : hint44.length = 44 ∧ (tailHints.zip hint44).all ok44 = true ∧ (hint44.map (·.2)).Nodup := by
  refine ⟨by decide, by decide +kernel, by decide⟩

/-! ### evaluation of the Poly tails -/

theorem monoEval_xs (n W : ℝ) (e : Mono) : monoEval (xs n W) e = n ^ (e.getD 0 0) * W ^ (e.getD 1 0) := by
  have h1 : ∀ e : Mono, monoEval (fun _ => (1 : ℝ)) e = 1 := by
    intro e; induction e with
    | nil => rfl
    | cons a e ih => simp only [monoEval]; rw [ih]; simp
  rcases e with _ | ⟨a, _ | ⟨b, e⟩⟩
  · simp [monoEval]
  · simp [monoEval, xs]
  · simp only [monoEval]
    have : (fun i => (fun i => xs n W (i + 1)) (i + 1)) = fun _ => (1 : ℝ) := by funext i; simp [xs]
    rw [this, h1]; simp [xs]

theorem trim4 (u : Nat → ℝ) (a b : Nat) : monoEval u (trimZeros [0, a, 0, b]) = u 1 ^ a * u 3 ^ b := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [trimZeros, monoEval]

theorem trim4' (u : Nat → ℝ) (a b : Nat) : monoEval u (trimZeros [0, 0, a, b]) = u 2 ^ a * u 3 ^ b := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [trimZeros, monoEval]

theorem eval_renR (u : Nat → ℝ) (p : Poly) : Poly.eval u (renR p) = Poly.eval (xs (u 1) (u 3)) p := by
  induction p with
  | nil => rfl
  | cons t p ih => simp only [renR, List.map_cons, Poly.eval] at ih ⊢; rw [ih, trim4, monoEval_xs]

theorem eval_renE (u : Nat → ℝ) (p : Poly) : Poly.eval u (renE p) = Poly.eval (xs (u 2) (u 3)) p := by
  induction p with
  | nil => rfl
  | cons t p ih => simp only [renE, List.map_cons, Poly.eval] at ih ⊢; rw [ih, trim4', monoEval_xs]

theorem tailAt_eval (u : Nat → ℝ) (i j x : Nat) : Poly.eval u (tailAt i j x) = realTail i j x (u 1) (u 2) (u 3) := by
  unfold tailAt realTail ev
  induction lev2 with
  | nil => rfl
  | cons m l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, Poly.eval_append, Poly.eval_mul, eval_renR, eval_renE]
    rw [ih]

/-- the valuation (a, b, c, W) -/
noncomputable def v4 (a b c W : ℝ) : Nat → ℝ := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else
  if i = 3 then W else 1

/-- **BATCH44-U-ALIGNMENT**: the U part of each entry equals the U part of its U class at every (b, c, W) -/
theorem entry_U_vals (k : Nat) (hk : k < 44) (a b c W : ℝ) :
    Poly.eval (v4 a b c W) (EL.S88.Batch.allEntries.getD k default).d.sf =
      kEval (tv b c W) ((ct (gd TailData.uRepC ((hint44.getD k default).2 - 1) 0)).getD 0 []) ∧
    Poly.eval (v4 a b c W) (EL.S88.Batch.allEntries.getD k default).d.s1 =
      kEval (tv b c W) ((ct (gd TailData.uRepC ((hint44.getD k default).2 - 1) 0)).getD 1 []) ∧
    Poly.eval (v4 a b c W) (EL.S88.Batch.allEntries.getD k default).d.s2 =
      kEval (tv b c W) ((ct (gd TailData.uRepC ((hint44.getD k default).2 - 1) 0)).getD 2 []) := by
  obtain ⟨hl, hc, -⟩ := align44
  obtain ⟨hl0, hc0⟩ := batch44_check
  have hlen : EL.S88.Batch.allEntries.length = 44 := by rw [EL.S88.Batch.coverage_length]
  have hth : tailHints.length = 44 := hl0
  have hm1 : (EL.S88.Batch.allEntries.getD k default, tailHints.getD k default) ∈ EL.S88.Batch.allEntries.zip tailHints := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩
  have hm2 : (tailHints.getD k default, hint44.getD k default) ∈ tailHints.zip hint44 := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩
  have h1 := List.all_eq_true.1 hc0 _ hm1
  have h2 := List.all_eq_true.1 hc _ hm2
  simp only [ok44, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨hr, he⟩, hri⟩, hle⟩, hpc⟩, hu⟩, hu0⟩ := h2
  obtain ⟨-, -, hv⟩ := uMatch_sound _ _ _ h1
  obtain ⟨e1, e2, e3⟩ := hv (v4 a b c W)
  have hk' : pc (hint44.getD k default).1.1 (hint44.getD k default).1.2 - 1 < 2907 := by
    have := (tail_of_class _ _ hr he hpc).1; omega
  have hum := (u_more _ hk' (by rw [hu]; exact hu0)).1
  rw [hu] at hum
  have tv1 := tail_vals _ _ hr he hpc b c W 0 (by norm_num)
  have tv2 := tail_vals _ _ hr he hpc b c W 1 (by norm_num)
  have tv3 := tail_vals _ _ hr he hpc b c W 2 (by norm_num)
  rw [hri, hle] at tv1 tv2 tv3
  have ev1 := tailAt_eval (v4 a b c W) (tailHints.getD k default).1 (tailHints.getD k default).2 1
  have ev2 := tailAt_eval (v4 a b c W) (tailHints.getD k default).1 (tailHints.getD k default).2 2
  have ev3 := tailAt_eval (v4 a b c W) (tailHints.getD k default).1 (tailHints.getD k default).2 3
  simp only [v4, show (1 : ℕ) ≠ 0 from by norm_num, show (2 : ℕ) ≠ 0 from by norm_num, show (3 : ℕ) ≠ 0 from by norm_num,
    show (2 : ℕ) ≠ 1 from by norm_num, show (3 : ℕ) ≠ 1 from by norm_num, show (3 : ℕ) ≠ 2 from by norm_num,
    if_false, if_true] at ev1 ev2 ev3
  refine ⟨?_, ?_, ?_⟩
  · rw [← e1]; simp only [uPart]; rw [ev1, tv1, hum 0 (by norm_num)]
  · rw [← e2]; simp only [uPart]; rw [ev2, tv2, hum 1 (by norm_num)]
  · rw [← e3]; simp only [uPart]; rw [ev3, tv3, hum 2 (by norm_num)]

/-! ### the region expressions at the region point of an actual path -/

theorem monoEval_one (e : Mono) : monoEval (fun _ => (1 : ℝ)) e = 1 := by
  induction e with
  | nil => rfl
  | cons a e ih => simp only [monoEval]; rw [ih]; simp

theorem monoExpr_eval (x : Nat → ℝ) : ∀ (args : List Expr) (e : Mono),
    (monoExpr args e).eval x = monoEval (fun i => (args.getD i 1).eval x) e
  | _, [] => by simp [monoExpr, monoEval]
  | [], k :: e => by
    simp only [monoExpr, List.getD_nil, Expr.eval_ofNat, Nat.cast_one]
    have : (fun _ : Nat => (1 : ℝ)) = fun _ => 1 := rfl
    rw [monoEval_one]
  | a :: as, k :: e => by
    simp only [monoExpr, Expr.eval_mul', Expr.eval_pow, monoEval, List.getD_cons_zero, List.getD_cons_succ]
    rw [monoExpr_eval x as e]

theorem substP_eval (x : Nat → ℝ) (args : List Expr) (p : Poly) :
    (EL.S88.substP args p).eval x = Poly.eval (fun i => (args.getD i 1).eval x) p := by
  induction p with
  | nil => simp [EL.S88.substP, Poly.eval, Expr.eval]
  | cons t p ih =>
    obtain ⟨c, e⟩ := t
    simp only [EL.S88.substP, Expr.eval_add', Expr.eval_mul', Poly.eval, ih, monoExpr_eval]
    simp [Expr.eval]

theorem formsW_eval (n : ℕ → ℝ) (m : ℕ) (W : ℝ) : (formsW (decide (Odd m))).eval (regionPt n m W) = W := by
  obtain ⟨eA, eB, eC, eN, eS0, eS1, ew⟩ := eval_base n m W
  have hPim := Pim_eq n m
  rcases Nat.even_or_odd m with h | h
  · have h1 : decide (Odd m) = false := by simp [Nat.not_odd_iff_even.2 h]
    rw [h1, show formsW false = zF - 1 from rfl]
    have eL1 : bL1F.eval (regionPt n m W) = beta n (m + 3) (m + 2) := by
      rw [betaL1_even m h, hPim]
      simp only [bL1F, fbE, faE, fcE, PpE, n0E, PiE, d1F, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, eA, eB, eC,
        eN, eS0, eS1, Nat.cast_one, Nat.cast_ofNat] <;> ring
    simp only [zF, Expr.eval_sub', Expr.eval_add', eL1, ew, Expr.eval_ofNat, Nat.cast_one]; ring
  · have h1 : decide (Odd m) = true := by simp [h]
    rw [h1, show formsW true = zE - 1 from rfl]
    have eL1 : bL1E.eval (regionPt n m W) = beta n (m + 3) (m + 2) := by
      rw [betaL1_eq m h, hPim]
      simp only [bL1E, fbE, faE, fcE, PpE, n0E, PiE, d1E, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, eA, eB, eC,
        eN, eS0, eS1, Nat.cast_one, Nat.cast_ofNat] <;> ring
    simp only [zE, Expr.eval_sub', Expr.eval_add', eL1, ew, Expr.eval_ofNat, Nat.cast_one]; ring

theorem args_eval (n : ℕ → ℝ) (m : ℕ) (W : ℝ) :
    (fun i => ([1 + A, 1 + B, 1 + C, formsW (decide (Odd m))].getD i 1).eval (regionPt n m W)) =
      v4 (n (m + 1)) (n (m + 2)) (n (m + 3)) W := by
  obtain ⟨eA, eB, eC, -, -, -, -⟩ := eval_base n m W
  funext i
  rcases i with _ | _ | _ | _ | i
  · simpa [v4] using eA
  · simpa [v4] using eB
  · simpa [v4] using eC
  · simpa [v4] using formsW_eval n m W
  · simp [v4]

/-- **BATCH44-U-CONTRIBUTION**: on every actual path with W ≥ W*, the U class of each of the 44 entries satisfies (C1)
against every U ratio of `Horig` at the cut L - 2 = m + 1, at (b, c) = (n_{m+2}, n_{m+3}). -/
theorem C1U_44 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (k : Nat) (hk : k < 44)
    (y : EL.Support.Row) (hy : y ∈ Horig n W (m + 1)) :
    let cls := gd TailData.uRepC ((hint44.getD k default).2 - 1) 0
    let b := n (m + 2)
    let c := n (m + 3)
    0 ≤ kEval (tv b c W) ((ct cls).getD 0 []) + y.1 * kEval (tv b c W) ((ct cls).getD 1 []) +
      y.2 * kEval (tv b c W) ((ct cls).getD 2 []) := by
  intro cls b c
  have hlen : EL.S88.Batch.allEntries.length = 44 := EL.S88.Batch.coverage_length
  have hmem : EL.S88.Batch.allEntries.getD k default ∈ EL.S88.Batch.allEntries := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hC := EL.S64.batch44_level3a n hn m W hW _ hmem
  simp only [EL.S88.uOf, substP_eval, args_eval] at hC
  obtain ⟨e1, e2, e3⟩ := entry_U_vals k hk (n (m + 1)) b c W
  rw [e1, e2, e3] at hC
  have hle := le_h (Horig n W (m + 1)) (by rw [Horig_eq]; exact EL.S64.Ht_ne n _) (-kEval (tv b c W) ((ct cls).getD 1 []),
    -kEval (tv b c W) ((ct cls).getD 2 [])) y hy
  unfold EL.S64.hO at hC
  unfold ip at hle
  simp only at hle
  linarith

end EL.U44
