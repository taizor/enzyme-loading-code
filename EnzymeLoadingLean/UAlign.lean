/-
  Phase 19: generic connection of a certified U part (a U part with (C1) on every piece) to the obligation (C1) of its
  U class, split off from U44 so that it does not depend on the Phase 02 batch.
  * evaluation lemmas of the Poly tails and of the region expressions (from U44, same names);
  * `uvals_of_match`: a U part that is the U part of a tail (`uMatch`) agrees with the U part of its U class (`ok44`);
  * `C1U_of_aligned`: (C1) on every piece, both parities, gives `EL.S88Asm.C1U` of the class on every actual path.
-/
import EnzymeLoadingLean.S88Asm
import EnzymeLoadingLean.ActualC1
import EnzymeLoadingLean.Tails
import EnzymeLoadingLean.S88Batch

instance : Inhabited EL.S88.UData := ⟨⟨[], [], []⟩⟩
deriving instance Inhabited for EL.S88.Batch.UEntry

namespace EL.U44
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.PrefixKP EL.Tails EL.Cone EL.Path EL.Support EL.S82

/-- the hint check of a (rise, last) pair `q.1`, its stored pair `q.2.1` and U class `q.2.2` -/
def ok44 (q : (Nat × Nat) × (Nat × Nat) × Nat) : Bool :=
  decide (q.2.1.1 < 144) && decide (q.2.1.2 < 33) && riseL.getD q.2.1.1 0 == q.1.1 && lastL.getD q.2.1.2 0 == q.1.2 &&
    pc q.2.1.1 q.2.1.2 != 0 && gd TailData.uOfC (pc q.2.1.1 q.2.1.2 - 1) 0 == q.2.2 && q.2.2 != 0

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

/-- **U-ALIGNMENT** (generic form of `entry_U_vals`): if the U part `d` is the U part of the tail `t` (`uMatch`) and
`(t, q)` passes `ok44`, then `d` and the U part of the U class `q.2 - 1` agree at every (b, c, W) -/
theorem uvals_of_match (d : UData) (t : Nat × Nat) (q : (Nat × Nat) × Nat) (h1 : uMatch t.1 t.2 d = true)
    (h2 : ok44 (t, q) = true) (a b c W : ℝ) :
    Poly.eval (v4 a b c W) d.sf = kEval (tv b c W) ((ct (gd TailData.uRepC (q.2 - 1) 0)).getD 0 []) ∧
    Poly.eval (v4 a b c W) d.s1 = kEval (tv b c W) ((ct (gd TailData.uRepC (q.2 - 1) 0)).getD 1 []) ∧
    Poly.eval (v4 a b c W) d.s2 = kEval (tv b c W) ((ct (gd TailData.uRepC (q.2 - 1) 0)).getD 2 []) := by
  simp only [ok44, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨hr, he⟩, hri⟩, hle⟩, hpc⟩, hu⟩, hu0⟩ := h2
  obtain ⟨-, -, hv⟩ := uMatch_sound _ _ _ h1
  obtain ⟨e1, e2, e3⟩ := hv (v4 a b c W)
  have hk' : pc q.1.1 q.1.2 - 1 < 2907 := by
    have := (tail_of_class _ _ hr he hpc).1; omega
  have hum := (u_more _ hk' (by rw [hu]; exact hu0)).1
  rw [hu] at hum
  have tv1 := tail_vals _ _ hr he hpc b c W 0 (by norm_num)
  have tv2 := tail_vals _ _ hr he hpc b c W 1 (by norm_num)
  have tv3 := tail_vals _ _ hr he hpc b c W 2 (by norm_num)
  rw [hri, hle] at tv1 tv2 tv3
  have ev1 := tailAt_eval (v4 a b c W) t.1 t.2 1
  have ev2 := tailAt_eval (v4 a b c W) t.1 t.2 2
  have ev3 := tailAt_eval (v4 a b c W) t.1 t.2 3
  simp only [v4, show (1 : ℕ) ≠ 0 from by norm_num, show (2 : ℕ) ≠ 0 from by norm_num, show (3 : ℕ) ≠ 0 from by norm_num,
    show (2 : ℕ) ≠ 1 from by norm_num, show (3 : ℕ) ≠ 1 from by norm_num, show (3 : ℕ) ≠ 2 from by norm_num,
    if_false, if_true] at ev1 ev2 ev3
  refine ⟨?_, ?_, ?_⟩
  · rw [← e1]; simp only [uPart]; rw [ev1, tv1, hum 0 (by norm_num)]
  · rw [← e2]; simp only [uPart]; rw [ev2, tv2, hum 1 (by norm_num)]
  · rw [← e3]; simp only [uPart]; rw [ev3, tv3, hum 2 (by norm_num)]


theorem h_congr_U (H H' : Finset Row) (hH : H.Nonempty) (hH' : H'.Nonempty) (e : H = H') (u : Row) :
    h H hH u = h H' hH' u := by subst e; rfl

theorem h_eq_hT (n : ℕ → ℝ) (W : ℝ) (t : ℕ) (u : Row) :
    h (Horig n W t) (by rw [Horig_eq]; exact EL.S64.Ht_ne n t) u = EL.S64.hT n t u :=
  h_congr_U _ _ _ _ (Horig_eq n W t) u

/-- **C1U from a certified U part** (generic form of `C1U_44`): a U part with (C1) on every piece, both parities,
that is the U part of a tail of the U class `q.2 - 1`, gives (C1) of that class on every actual path with W ≥ W* -/
theorem C1U_of_aligned (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (d : UData)
    (hC : ∀ (todd : Bool) (k : Nat), k < 8 → ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) →
      (∀ g ∈ (stmt (uOf d) todd k).2, 0 ≤ g.eval x) → 0 ≤ (stmt (uOf d) todd k).1.eval x)
    (t : Nat × Nat) (q : (Nat × Nat) × Nat) (h1 : uMatch t.1 t.2 d = true) (h2 : ok44 (t, q) = true) :
    EL.S88Asm.C1U n W m (q.2 - 1) := by
  intro y hy
  have hC' := EL.S64.actual_C1 (uOf d) hC n hn m W hW
  simp only [EL.S88.uOf, substP_eval, args_eval] at hC'
  obtain ⟨e1, e2, e3⟩ := uvals_of_match d t q h1 h2 (n (m + 1)) (n (m + 2)) (n (m + 3)) W
  rw [e1, e2, e3] at hC'
  have hle := le_h (Horig n W (m + 1)) (by rw [Horig_eq]; exact EL.S64.Ht_ne n _)
    (-kEval (tv (n (m + 2)) (n (m + 3)) W) ((ct (gd TailData.uRepC (q.2 - 1) 0)).getD 1 []),
    -kEval (tv (n (m + 2)) (n (m + 3)) W) ((ct (gd TailData.uRepC (q.2 - 1) 0)).getD 2 [])) y hy
  rw [h_eq_hT] at hle
  unfold ip at hle
  simp only at hle
  linarith

end EL.U44
