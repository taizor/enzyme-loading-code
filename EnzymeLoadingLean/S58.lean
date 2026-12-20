/-
  Phase 16: **Lemma S56** (levels, factorization at internal cuts of level 0 and 3) on words of the stored letters, and
  **Proposition S58** (reduction to connected words) with an abstract threshold.

  A path of T tiers is closed (entered at f = state 1; tier 0 first letters) or open-start (entered at the level-0
  state 0; tier 0 middle letters); the last tier carries last letters.  A word w chooses a stored letter for every tier
  (sizes N u, integers ≥ 1); its value is the (start, final) entry of the product of the real letter matrices.
  The level at the cut after c tiers is the start level plus the level shifts of the first c letters (every stored
  letter has one shift, `uni_ok`).  A word is connected when no internal cut (1 ≤ c < T) is at level 0 or 3.

  S58 (as in the supplement): if (H0) W* ≥ 2 n_u - 1 on every tier, (H1) W* of a sub-path is at most W* of the path,
  and (H2) every connected word of every path of either type is nonnegative for W ≥ W*, then every word of every path
  of either type is nonnegative for W ≥ W*.  The threshold W* is a parameter (`Wst`).
-/
import EnzymeLoadingLean.S57

namespace EL.S58
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen Finset

/-- equalities of tier types by cases -/
syntax "tt_solve" : tactic
macro_rules | `(tactic| tt_solve) => `(tactic| (unfold tierType; split_ifs <;> (try simp_all) <;> omega))

abbrev Mat := Matrix (Fin 20) (Fin 20) ℝ

/-! ## Words and their values -/

/-- the stored letter at tier c of a word of a T-tier path -/
def letAt (closed : Bool) (T : ℕ) (w : ℕ → ℕ) (c : ℕ) : Ent := letterOf (tierType closed T c) (w c)

noncomputable def tierMat (closed : Bool) (T : ℕ) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (c : ℕ) : Mat :=
  mat (letAt closed T w c) (N c) W

/-- the product of k consecutive matrices from index a -/
noncomputable def prodFrom (f : ℕ → Mat) (a : ℕ) : ℕ → Mat
  | 0 => 1
  | k + 1 => prodFrom f a k * f (a + k)

theorem prodFrom_add (f : ℕ → Mat) (a j : ℕ) : ∀ k, prodFrom f a (j + k) = prodFrom f a j * prodFrom f (a + j) k
  | 0 => by simp [prodFrom]
  | k + 1 => by
    rw [show j + (k + 1) = (j + k) + 1 by omega, prodFrom, prodFrom_add f a j k, prodFrom, mul_assoc,
      show a + (j + k) = a + j + k by omega]

theorem prodFrom_congr (f g : ℕ → Mat) (a b : ℕ) : ∀ k, (∀ u < k, f (a + u) = g (b + u)) →
    prodFrom f a k = prodFrom g b k
  | 0, _ => rfl
  | k + 1, h => by
    rw [prodFrom, prodFrom, prodFrom_congr f g a b k (fun u hu => h u (by omega)), h k (by omega)]

def startSt (closed : Bool) : Fin 20 := if closed then 1 else 0

/-- the value of a word: the (start, final) entry of the product -/
noncomputable def val (closed : Bool) (T : ℕ) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) : ℝ :=
  prodFrom (tierMat closed T N W w) 0 T (startSt closed) 19

/-- a word of a path: at least one tier (two for a closed path), stored letters of the tier types -/
def Valid (closed : Bool) (T : ℕ) (w : ℕ → ℕ) : Prop :=
  1 ≤ T ∧ (closed → 2 ≤ T) ∧ ∀ c < T, w c < cntOf (tierType closed T c)

theorem letAt_mem {closed : Bool} {T : ℕ} {w : ℕ → ℕ} (hv : Valid closed T w) {c : ℕ} (hc : c < T) :
    letAt closed T w c ∈ dbOf (tierType closed T c) :=
  letterOf_mem _ (tierType_lt closed T c) _ (hv.2.2 c hc)

/-! ## Levels -/

/-- the level shift of a stored letter (read from its first entry) -/
def shOf (L : Ent) : ℤ := match L with
  | [] => 0
  | e :: _ => (levN e.2.1 : ℤ) - levN e.1

/-- every entry of every stored letter has the shift of the letter -/
def uniOK (t : Nat) : Bool :=
  (dbOf t).all (fun L => L.all (fun e =>
    levN e.2.1 + levN (L.headD (0, 0, [])).1 == levN e.1 + levN (L.headD (0, 0, [])).2.1))

theorem uni_ok : uniOK 0 = true ∧ uniOK 1 = true ∧ uniOK 2 = true := by decide +kernel

theorem entry_shift (t : Nat) (ht : t < 3) (L : Ent) (hL : L ∈ dbOf t) (e : Nat × Nat × List Nat) (he : e ∈ L) :
    (levN e.2.1 : ℤ) = levN e.1 + shOf L := by
  have hok : uniOK t = true := by interval_cases t; exacts [uni_ok.1, uni_ok.2.1, uni_ok.2.2]
  have h := List.all_eq_true.1 (List.all_eq_true.1 hok L hL) e he
  cases L with
  | nil => simp at he
  | cons e0 L =>
    simp only [List.headD_cons, beq_iff_eq] at h
    simp only [shOf]; omega

theorem key_of_ne (L : Ent) (n W : ℝ) (x y : Fin 20) (h : mat L n W x y ≠ 0) :
    ∃ e ∈ L, e.1 = x.val ∧ e.2.1 = y.val := by
  by_contra hne
  push_neg at hne
  exact h (ev_zero_of L n W x.val y.val (fun e he h1 h2 => absurd h2 (hne e he h1)))

/-- the level at the cut after c tiers -/
def lvl (closed : Bool) (T : ℕ) (w : ℕ → ℕ) (c : ℕ) : ℤ :=
  (levN (startSt closed).val : ℤ) + ∑ u ∈ range c, shOf (letAt closed T w u)

/-- connected: no internal cut at level 0 or 3 -/
def Connected (closed : Bool) (T : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ c, 1 ≤ c → c < T → lvl closed T w c ≠ 0 ∧ lvl closed T w c ≠ 3

theorem prod_level (closed : Bool) (T : ℕ) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (hv : Valid closed T w) (a : ℕ) :
    ∀ k, a + k ≤ T → ∀ i j : Fin 20, prodFrom (tierMat closed T N W w) a k i j ≠ 0 →
      (levN j.val : ℤ) = levN i.val + ∑ u ∈ range k, shOf (letAt closed T w (a + u))
  | 0, _, i, j, h => by
    simp only [prodFrom, Matrix.one_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    subst h; simp
  | k + 1, hk, i, j, h => by
    rw [prodFrom, Matrix.mul_apply] at h
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : prodFrom (tierMat closed T N W w) a k i x ≠ 0 := left_ne_zero_of_mul hx
    have h2 : tierMat closed T N W w (a + k) x j ≠ 0 := right_ne_zero_of_mul hx
    have ih := prod_level closed T N W w hv a k (by omega) i x h1
    obtain ⟨e, he, hex, hey⟩ := key_of_ne _ _ _ x j h2
    have hs := entry_shift _ (tierType_lt closed T (a + k)) _ (letAt_mem hv (by omega)) e he
    rw [hex, hey] at hs
    rw [Finset.sum_range_succ]; linarith

theorem levN_zero : ∀ k : Fin 20, levN k.val = 0 → k = 0 := by decide
theorem levN_three : ∀ k : Fin 20, levN k.val = 3 → k = 19 := by decide

/-- at a cut of level ℓ, the prefix product from the start is supported on the states of level ℓ -/
theorem prefix_support (closed : Bool) (T : ℕ) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (hv : Valid closed T w) (c : ℕ)
    (hc : c ≤ T) (k : Fin 20) (hk : (levN k.val : ℤ) ≠ lvl closed T w c) :
    prodFrom (tierMat closed T N W w) 0 c (startSt closed) k = 0 := by
  by_contra h
  have := prod_level closed T N W w hv 0 c (by omega) _ k h
  simp only [zero_add] at this
  exact hk (by rw [this]; rfl)

/-! ## Positivity of the entries into Lo and out of Up (Lemma S56) -/

theorem ev_nonneg_of (L : Ent) (n W : ℝ) (x y : Nat)
    (h : ∀ e ∈ L, e.1 = x → e.2.1 = y → 0 ≤ Poly.eval (xs n W) (decodeP e.2.2)) : 0 ≤ ev L n W x y := by
  unfold ev
  induction L with
  | nil => simp [entryP, Poly.eval]
  | cons e L ih =>
    have ih' := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    simp only [entryP, List.foldr_cons] at ih' ⊢
    split_ifs with hk
    · simp only [Bool.and_eq_true, beq_iff_eq] at hk
      rw [Poly.eval_append]
      exact add_nonneg (h e List.mem_cons_self hk.1 hk.2) ih'
    · exact ih'

section pos
variable (closed : Bool) (T : ℕ) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (hv : Valid closed T w)
  (hN : ∀ u, 1 ≤ N u) (hW : ∀ u < T, 2 * (N u : ℝ) - 1 ≤ W)
include hv hN hW

/-- entries into Lo = {0, f} come only from Lo and are positive: the products are ≥ 0 on Lo columns -/
theorem lo_nonneg (a : ℕ) : ∀ k, a + k ≤ T → ∀ (s x : Fin 20), isLo x.val = true →
    0 ≤ prodFrom (tierMat closed T N W w) a k s x
  | 0, _, s, x, _ => by
    simp only [prodFrom, Matrix.one_apply]; split_ifs <;> norm_num
  | k + 1, hk, s, x, hx => by
    rw [prodFrom, Matrix.mul_apply]
    refine Finset.sum_nonneg (fun y _ => ?_)
    by_cases hkey : ∃ e ∈ letAt closed T w (a + k), e.1 = y.val ∧ e.2.1 = x.val
    · obtain ⟨e, he, hey, hex⟩ := hkey
      have hmem := letAt_mem hv (show a + k < T by omega)
      have hlo := (lo_up_pos _ (tierType_lt closed T (a + k)) _ hmem e he (N (a + k)) W (by exact_mod_cast hN _)
        (hW _ (by omega))).1 (by rw [hex]; exact hx)
      rw [hey] at hlo
      refine mul_nonneg (lo_nonneg a k (by omega) s y hlo.1) ?_
      refine ev_nonneg_of _ _ _ _ _ (fun e' he' h1 h2 => ?_)
      have := (lo_up_pos _ (tierType_lt closed T (a + k)) _ hmem e' he' (N (a + k)) W
        (by exact_mod_cast hN _) (hW _ (by omega))).1 (by rw [h2]; exact hx)
      exact le_of_lt this.2
    · push_neg at hkey
      have : tierMat closed T N W w (a + k) y x = 0 :=
        ev_zero_of _ _ _ _ _ (fun e he h1 h2 => absurd h2 (hkey e he h1))
      rw [this, mul_zero]

/-- entries out of Up = {g, final} go only to Up and are positive -/
theorem up_nonneg (a : ℕ) : ∀ k, a + k ≤ T → ∀ (i : Fin 20), isUp i.val = true → ∀ j : Fin 20,
    0 ≤ prodFrom (tierMat closed T N W w) a k i j ∧
      (prodFrom (tierMat closed T N W w) a k i j ≠ 0 → isUp j.val = true)
  | 0, _, i, hi, j => by
    simp only [prodFrom, Matrix.one_apply]
    refine ⟨by split_ifs <;> norm_num, fun h => ?_⟩
    split_ifs at h with hij
    · rw [← hij]; exact hi
    · exact absurd rfl h
  | k + 1, hk, i, hi, j => by
    have hmem := letAt_mem hv (show a + k < T by omega)
    have hterm : ∀ y : Fin 20, 0 ≤ prodFrom (tierMat closed T N W w) a k i y * tierMat closed T N W w (a + k) y j ∧
        (prodFrom (tierMat closed T N W w) a k i y * tierMat closed T N W w (a + k) y j ≠ 0 → isUp j.val = true) := by
      intro y
      by_cases hP : prodFrom (tierMat closed T N W w) a k i y = 0
      · simp [hP]
      · have ih := up_nonneg a k (by omega) i hi y
        have hy := ih.2 hP
        have hM : 0 ≤ tierMat closed T N W w (a + k) y j := by
          refine ev_nonneg_of _ _ _ _ _ (fun e he h1 _ => ?_)
          have := (lo_up_pos _ (tierType_lt closed T (a + k)) _ hmem e he (N (a + k)) W
            (by exact_mod_cast hN _) (hW _ (by omega))).2 (by rw [h1]; exact hy)
          exact le_of_lt this.2
        refine ⟨mul_nonneg ih.1 hM, fun hne => ?_⟩
        obtain ⟨e, he, hey, hej⟩ := key_of_ne _ _ _ y j (right_ne_zero_of_mul hne)
        have := (lo_up_pos _ (tierType_lt closed T (a + k)) _ hmem e he (N (a + k)) W
          (by exact_mod_cast hN _) (hW _ (by omega))).2 (by rw [hey]; exact hy)
        rw [← hej]; exact this.1
    rw [prodFrom, Matrix.mul_apply]
    refine ⟨Finset.sum_nonneg (fun y _ => (hterm y).1), fun h => ?_⟩
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (hterm y).2 hy

end pos

/-- the entries f → final of the first letters are ≥ 0 on the domain -/
def fin1OK : Bool := TierDB.firstL.all (fun L => allNonneg (substN (entryP L 1 19)))

theorem fin1_ok : fin1OK = true := by decide +kernel

theorem first_fin_nonneg (g : ℕ) (n W : ℝ) (hn : 1 ≤ n) (hW : 2 * n - 1 ≤ W) : 0 ≤ ev (letterOf 0 g) n W 1 19 := by
  by_cases hg : g < cntOf 0
  · have hmem : letterOf 0 g ∈ TierDB.firstL := letterOf_mem 0 (by norm_num) g hg
    have h := List.all_eq_true.1 fin1_ok _ hmem
    unfold ev; rw [eval_domain]
    exact Poly.eval_nonneg _ (xs_nonneg _ _ (by linarith) (by linarith)) _ h
  · have : letterOf 0 g = [] := by
      rw [letterOf_eq]; exact List.getD_eq_default _ _ (by rw [cntOf_len 0 (by norm_num)]; omega)
    rw [this]; simp [ev, entryP, Poly.eval]

/-! ## Factorization at a cut -/

theorem val_split (closed : Bool) (T : ℕ) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (c : ℕ) (hc : c ≤ T) :
    val closed T N W w = ∑ k : Fin 20, prodFrom (tierMat closed T N W w) 0 c (startSt closed) k *
      prodFrom (tierMat closed T N W w) c (T - c) k 19 := by
  unfold val
  have h := prodFrom_add (tierMat closed T N W w) 0 c (T - c)
  rw [show c + (T - c) = T by omega, zero_add] at h
  rw [h, Matrix.mul_apply]

theorem val_single (closed : Bool) (T : ℕ) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (hv : Valid closed T w) (c : ℕ)
    (hc : c ≤ T) (k0 : Fin 20) (hk0 : ∀ k : Fin 20, (levN k.val : ℤ) = lvl closed T w c → k = k0) :
    val closed T N W w = prodFrom (tierMat closed T N W w) 0 c (startSt closed) k0 *
      prodFrom (tierMat closed T N W w) c (T - c) k0 19 := by
  rw [val_split closed T N W w c hc]
  refine Finset.sum_eq_single k0 (fun k _ hk => ?_) (by simp)
  rw [prefix_support closed T N W w hv c hc k (fun h => hk (hk0 k h)), zero_mul]

/-- the suffix after an internal cut is an open-start path -/
theorem suffix_eq (closed : Bool) (T : ℕ) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (c : ℕ) (hc1 : 1 ≤ c) :
    prodFrom (tierMat closed T N W w) c (T - c) =
      prodFrom (tierMat false (T - c) (fun u => N (u + c)) W (fun u => w (u + c))) 0 (T - c) := by
  refine prodFrom_congr _ _ c 0 (T - c) (fun u hu => ?_)
  have ht : tierType closed T (c + u) = tierType false (T - c) (0 + u) := by tt_solve
  simp only [tierMat, letAt, ht, show 0 + u + c = c + u by omega]

/-- the word of the prefix path of c tiers whose last letter is j -/
def wq (w : ℕ → ℕ) (c j : ℕ) : ℕ → ℕ := fun u => if u = c - 1 then j else w u

theorem prefix_eq (closed : Bool) (T : ℕ) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (c j : ℕ) (hcT : c < T) :
    prodFrom (tierMat closed T N W w) 0 (c - 1) = prodFrom (tierMat closed c N W (wq w c j)) 0 (c - 1) := by
  refine prodFrom_congr _ _ 0 0 (c - 1) (fun u hu => ?_)
  have ht : tierType closed T (0 + u) = tierType closed c (0 + u) := by tt_solve
  simp only [tierMat, letAt, ht, wq, show 0 + u ≠ c - 1 by omega, ↓reduceIte]

theorem val_prefix (closed : Bool) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (c j : ℕ) (hc : 1 ≤ c) :
    val closed c N W (wq w c j) = ∑ x : Fin 20, prodFrom (tierMat closed c N W (wq w c j)) 0 (c - 1)
      (startSt closed) x * ev (letterOf 2 j) (N (c - 1)) W x.val 19 := by
  unfold val
  conv_lhs => rw [show c = (c - 1) + 1 by omega, prodFrom, zero_add]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have ht : tierType closed c (c - 1) = 2 := by tt_solve
  simp only [tierMat, letAt, wq, ↓reduceIte, show c - 1 + 1 = c by omega]
  rw [ht]; rfl

/-! ## Tier types at cuts -/

theorem tt_suffix (closed : Bool) (T c u : ℕ) (hc1 : 1 ≤ c) (hu : u < T - c) :
    tierType false (T - c) u = tierType closed T (u + c) := by tt_solve
theorem tt_first (T : ℕ) (hT : 2 ≤ T) : tierType true T 0 = 0 := by tt_solve
theorem tt_mid (closed : Bool) (T c : ℕ) (hc1 : 1 ≤ c) (hcT : c < T) (hnf : ¬ (closed = true ∧ c = 1)) :
    tierType closed T (c - 1) = 1 := by
  cases closed
  · tt_solve
  · have : c ≠ 1 := fun h => hnf ⟨rfl, h⟩
    tt_solve
theorem tt_last (closed : Bool) (c : ℕ) (hc1 : 1 ≤ c) : tierType closed c (c - 1) = 2 := by tt_solve
theorem tt_pre (closed : Bool) (T c u : ℕ) (hcT : c < T) (hu : u < c) (hu1 : u ≠ c - 1) :
    tierType closed c u = tierType closed T u := by tt_solve

/-! ## Proposition S58 -/

/-- a piece of an ambient path of L tiers (closed if `amb`): the sub-path on tiers a, …, a + T - 1, closed only as a
prefix of a closed ambient path, open-start otherwise (in a closed ambient path only from tier a ≥ 1, as in S60) -/
def Piece (amb closed : Bool) (a T L : ℕ) : Prop :=
  a + T ≤ L ∧ (closed = true → amb = true ∧ a = 0) ∧ (closed = false → amb = true → 1 ≤ a)

/-- **Proposition S58** (reduction to connected words, in the form of S60).  Fix an ambient path of L tiers with sizes
N ≥ 1 and W ≥ 2 N_u - 1 on every tier.  If every connected word of every piece is nonnegative at this W, then every word
of every piece, in particular of the ambient path, is nonnegative.  No threshold and no comparison of thresholds enter;
these belong to the proofs that connected words are nonnegative. -/
theorem reduction (amb : Bool) (L : ℕ) (N : ℕ → ℕ) (W : ℝ) (hN : ∀ u, 1 ≤ N u)
    (hWL : ∀ u < L, 2 * (N u : ℝ) - 1 ≤ W)
    (H2 : ∀ (closed : Bool) (a T : ℕ) (w : ℕ → ℕ), Piece amb closed a T L → Valid closed T w →
      Connected closed T w → 0 ≤ val closed T (fun u => N (u + a)) W w) :
    ∀ (closed : Bool) (a T : ℕ) (w : ℕ → ℕ), Piece amb closed a T L → Valid closed T w →
      0 ≤ val closed T (fun u => N (u + a)) W w := by
  intro closed a T
  induction T using Nat.strong_induction_on generalizing closed a with
  | _ T ih =>
  intro w hp hv
  by_cases hcon : Connected closed T w
  · exact H2 closed a T w hp hv hcon
  have hW : ∀ u < T, 2 * ((fun u => N (u + a)) u : ℝ) - 1 ≤ W := fun u hu => hWL _ (by have := hp.1; omega)
  have hN' : ∀ u, 1 ≤ (fun u => N (u + a)) u := fun u => hN _
  unfold Connected at hcon; push_neg at hcon
  obtain ⟨c, hc1, hcT, hlev⟩ := hcon
  by_cases h0 : lvl closed T w c = 0
  · -- level 0: a nonnegative prefix times an open-start piece
    rw [val_single closed T _ W w hv c (by omega) 0 (fun k hk => levN_zero k (by rw [h0] at hk; exact_mod_cast hk)),
      suffix_eq closed T _ W w c hc1]
    refine mul_nonneg (lo_nonneg closed T _ W w hv hN' hW 0 c (by omega) _ 0 (by decide)) ?_
    have e : (fun u => (fun u => N (u + a)) (u + c)) = (fun u => N (u + (a + c))) := by
      funext u; simp only; congr 1; omega
    rw [e]
    refine ih (T - c) (by omega) false (a + c) (fun u => w (u + c))
      ⟨by have := hp.1; omega, by simp, fun _ _ => by omega⟩ ⟨by omega, by simp, fun u hu => ?_⟩
    rw [tt_suffix closed T c u hc1 hu]; exact hv.2.2 _ (by omega)
  · -- level 3: the suffix from the final state is ≥ 0, the prefix is a word of a shorter piece (S57)
    have h3 : lvl closed T w c = 3 := by tauto
    rw [val_single closed T _ W w hv c (by omega) 19 (fun k hk => levN_three k (by rw [h3] at hk; exact_mod_cast hk))]
    refine mul_nonneg ?_ (up_nonneg closed T _ W w hv hN' hW c (T - c) (by omega) 19 (by decide) 19).1
    by_cases hfirst : closed = true ∧ c = 1
    · obtain ⟨rfl, rfl⟩ := hfirst
      simp only [prodFrom, one_mul, zero_add, startSt, ↓reduceIte, tierMat, letAt]
      rw [tt_first T (hv.2.1 rfl)]
      exact first_fin_nonneg _ _ _ (by exact_mod_cast hN a) (hWL a (by have := hp.1; have := hv.2.1 rfl; omega))
    · have hmid : tierType closed T (c - 1) = 1 := tt_mid closed T c hc1 hcT hfirst
      have hsplit : prodFrom (tierMat closed T (fun u => N (u + a)) W w) 0 c (startSt closed) 19 =
          ∑ x : Fin 20, prodFrom (tierMat closed T (fun u => N (u + a)) W w) 0 (c - 1) (startSt closed) x *
            ev (letterOf 1 (w (c - 1))) (N (c - 1 + a)) W x.val 19 := by
        conv_lhs => rw [show c = (c - 1) + 1 by omega]
        rw [prodFrom, zero_add, Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        unfold tierMat letAt; rw [hmid]; rfl
      rw [hsplit]
      rcases EL.S57.S57_col (w (c - 1)) (N (c - 1 + a)) W with h0 | ⟨j, hj, hcol⟩
      · simp [h0]
      · rw [Finset.sum_congr rfl (fun x _ => by rw [hcol x.val]), prefix_eq closed T _ W w c j hcT]
        rw [show (N (c - 1 + a) : ℝ) = ((fun u => N (u + a)) (c - 1) : ℝ) from rfl,
          ← val_prefix closed _ W w c j hc1]
        refine ih c hcT closed a (wq w c j) ⟨by have := hp.1; omega, hp.2.1, hp.2.2⟩
          ⟨hc1, fun hcl => ?_, fun u hu => ?_⟩
        · cases closed
          · simp at hcl
          · simp at hfirst; omega
        · unfold wq
          by_cases hu1 : u = c - 1
          · rw [if_pos hu1, hu1, tt_last closed c hc1]; exact hj
          · rw [if_neg hu1, tt_pre closed T c u hcT hu hu1]; exact hv.2.2 u (by omega)

/-- S58 in the threshold form of the supplement: (H0) the threshold is ≥ 2 n_u - 1 on every tier, (H1) the threshold
of a sub-path is at most that of the path, (H2) connected words of every path are nonnegative above its threshold. -/
theorem reduction_threshold (Wst : (ℕ → ℕ) → ℕ → ℝ)
    (H0 : ∀ (N : ℕ → ℕ) (T : ℕ), (∀ u, 1 ≤ N u) → ∀ u < T, 2 * (N u : ℝ) - 1 ≤ Wst N T)
    (H1 : ∀ (N : ℕ → ℕ) (a T' T : ℕ), (∀ u, 1 ≤ N u) → 1 ≤ T' → a + T' ≤ T →
      Wst (fun u => N (u + a)) T' ≤ Wst N T)
    (H2 : ∀ (closed : Bool) (T : ℕ) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ), Valid closed T w → (∀ u, 1 ≤ N u) →
      Wst N T ≤ W → Connected closed T w → 0 ≤ val closed T N W w) :
    ∀ (closed : Bool) (T : ℕ) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ), Valid closed T w → (∀ u, 1 ≤ N u) →
      Wst N T ≤ W → 0 ≤ val closed T N W w := by
  intro closed T N W w hv hN hWT
  have h := reduction closed T N W hN (fun u hu => le_trans (H0 N T hN u hu) hWT)
    (fun cl a T' w' hp hv' hc => H2 cl T' _ W w' hv' (fun u => hN _)
      (le_trans (H1 N a T' T hN hv'.1 hp.1) hWT) hc) closed 0 T w
    ⟨by omega, fun h => ⟨h, rfl⟩, fun _ h => by subst h; simp_all⟩ hv
  simpa using h

end EL.S58
