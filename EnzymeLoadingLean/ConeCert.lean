/-
  Phase 06 (C): the generator cones of Lemma S55 (cone part) as general theorems.
  * C2 `cert_sound`: a certificate den·V = Σ num_i·G_i (entrywise polynomial identity in (n, W)) whose den and num_i,
    after n = a + 1, W = s + 2a + 1, have coefficients of one sign and den a nonzero constant term, gives
    V = Σ c_i G_i with c_i = num_i/den ≥ 0 on the whole domain n ≥ 1, W ≥ 2n - 1 (boundaries included);
    the substitution and every identity are checked in Lean (`certOK`), not imported.
  * C3 `InCone`, `inCone_mul`, `word_inCone`, `word_entry_nonneg`: nonnegative combinations are closed under products,
    so a word of letters is a nonnegative combination of generator words, and nonnegativity of an entry on all generator
    words gives it on all words (any length, tier-dependent sizes).
  * C4 `ucone_*`: F(s) = s_f - h(-s_U) is positively homogeneous and superadditive; nonnegative combinations of parts with
    F ≥ 0 (and of e_f) have F ≥ 0.
  * C5 `generator_domain`: W ≥ W* gives W ≥ 2 n_t - 1 for every tier t of the path (no use of H1).
  * C6 `pilot_ok`: the pilot certificates of EL.ConeData, checked by the kernel against the stored letters.
-/
import EnzymeLoadingLean.Derivation
import EnzymeLoadingLean.ConeCertData
import EnzymeLoadingLean.BothG

namespace EL.Cone
open EL EL.S88 EL.Support EL.Deriv Finset

/-! ### polynomial substitution n = a + 1, W = s + 2a + 1 -/

def powP (p : Poly) : Nat → Poly
  | 0 => [(1, [])]
  | k + 1 => Poly.mul p (powP p k)

theorem eval_powP (x : Nat → ℝ) (p : Poly) (k : Nat) : Poly.eval x (powP p k) = Poly.eval x p ^ k := by
  induction k with
  | zero => simp [powP, Poly.eval, monoEval]
  | succ k ih => rw [powP, Poly.eval_mul, ih, pow_succ]; ring

/-- n = a + 1 and W = s + 2a + 1 as polynomials in (a, s) = (variable 0, variable 1) -/
def pN : Poly := [(1, []), (1, [1])]
def pW : Poly := [(1, [0, 1]), (2, [1]), (1, [])]

def substT (t : Int × Mono) : Poly :=
  Poly.mul [(t.1, [])] (Poly.mul (powP pN (t.2.getD 0 0)) (powP pW (t.2.getD 1 0)))

/-- p(n, W) rewritten in (a, s) -/
def substP (p : Poly) : Poly := p.foldr (fun t acc => substT t ++ acc) []

theorem monoEval_one (e : Mono) : monoEval (fun _ => (1 : ℝ)) e = 1 := by
  induction e with
  | nil => simp [monoEval]
  | cons a e ih => simp [monoEval, ih]

theorem monoEval_xs (n W : ℝ) (e : Mono) : monoEval (xs n W) e = n ^ (e.getD 0 0) * W ^ (e.getD 1 0) := by
  rcases e with _ | ⟨a, _ | ⟨b, e⟩⟩
  · simp [monoEval]
  · simp [monoEval, xs]
  · have h2 : (fun i => xs n W (i + 1 + 1)) = fun _ => (1 : ℝ) := by funext i; simp [xs]
    show xs n W 0 ^ a * (xs n W (0 + 1) ^ b * monoEval (fun i => xs n W (i + 1 + 1)) e) = _
    rw [h2, monoEval_one]; simp [xs]

theorem eval_substT (a s : ℝ) (t : Int × Mono) :
    Poly.eval (xs a s) (substT t) = (t.1 : ℝ) * (a + 1) ^ (t.2.getD 0 0) * (s + 2 * a + 1) ^ (t.2.getD 1 0) := by
  have hN : Poly.eval (xs a s) pN = a + 1 := by simp [pN, Poly.eval, monoEval, xs]; ring
  have hW : Poly.eval (xs a s) pW = s + 2 * a + 1 := by simp [pW, Poly.eval, monoEval, xs]; ring
  simp only [substT, Poly.eval_mul, eval_powP, hN, hW]; simp [Poly.eval, monoEval]; ring

/-- **substitution**: p(n, W) at n = a + 1, W = s + 2a + 1 is (substP p)(a, s) -/
theorem eval_substP (a s : ℝ) (p : Poly) :
    Poly.eval (xs a s) (substP p) = Poly.eval (xs (a + 1) (s + 2 * a + 1)) p := by
  induction p with
  | nil => simp [substP, Poly.eval]
  | cons t p ih =>
    simp only [substP, List.foldr] at ih ⊢
    rw [Poly.eval_append, ih, eval_substT, Poly.eval, monoEval_xs]; ring

/-- the substitution, normalized (like terms combined) -/
def substN (p : Poly) : Poly := norm (substP p)

theorem eval_substN (a s : ℝ) (p : Poly) :
    Poly.eval (xs a s) (substN p) = Poly.eval (xs (a + 1) (s + 2 * a + 1)) p := by
  rw [substN, Poly.eval_norm, eval_substP]

/-! ### single-signed polynomials -/

def constSum (p : Poly) : Int := ((p.filter (fun t => t.2.all (· == 0))).map (·.1)).sum

theorem monoEval_allzero (x : Nat → ℝ) (e : Mono) (h : e.all (· == 0) = true) : monoEval x e = 1 := by
  induction e generalizing x with
  | nil => simp [monoEval]
  | cons a e ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [monoEval, h.1, ih _ h.2]

theorem eval_ge_constSum (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) (p : Poly) (h : allNonneg p = true) :
    (constSum p : ℝ) ≤ Poly.eval x p := by
  induction p with
  | nil => simp [constSum, Poly.eval]
  | cons t p ih =>
    obtain ⟨c, e⟩ := t
    simp only [allNonneg, Bool.and_eq_true] at h
    have hc := nonnegCoeff_spec c h.1
    have ih' := ih h.2
    unfold constSum at ih' ⊢
    rw [List.filter_cons]
    simp only [Poly.eval]
    split_ifs with he
    · simp only [List.map_cons, List.sum_cons]; rw [Int.cast_add]
      rw [monoEval_allzero x e he]; linarith
    · have := mul_nonneg (by exact_mod_cast hc : (0 : ℝ) ≤ c) (monoEval_nonneg e x hx)
      linarith

/-- den and the num_i have one sign on a, s ≥ 0, den with a nonzero constant term -/
def signOK (den : Poly) (nums : List Poly) : Bool :=
  (allNonneg (substN den) && decide (0 < constSum (substN den)) && nums.all (fun p => allNonneg (substN p))) ||
  (allNonneg (pneg (substN den)) && decide (0 < constSum (pneg (substN den))) &&
    nums.all (fun p => allNonneg (pneg (substN p))))

/-! ### letters as real matrices, and the certificate identity -/

abbrev Mat := Matrix (Fin 20) (Fin 20) ℝ

def keysOf (L : Ent) : List (Nat × Nat) := L.map (fun e => (e.1, e.2.1))

theorem entryP_nil_of (L : Ent) (x y : Nat) (h : (x, y) ∉ keysOf L) : entryP L x y = [] := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [keysOf, List.map_cons, List.mem_cons, not_or] at h
    simp only [entryP, List.foldr] at ih ⊢
    rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; intro he; exact h.1 (by rw [← he.1, ← he.2]))]
    exact ih h.2

/-- Σ_i num_i ⊗ entry of G_i -/
def rhsP (nums : List Poly) (Gs : List Ent) (x y : Nat) : Poly :=
  (List.zipWith (fun p G => Poly.mul p (entryP G x y)) nums Gs).foldr (· ++ ·) []

/-- **the certificate check**: support of the right length, the identity at every key, the signs -/
def certOK (V : Ent) (Gs : List Ent) (den : Poly) (nums : List Poly) : Bool :=
  nums.length == Gs.length && signOK den nums &&
    (keysOf V ++ (Gs.map keysOf).flatten).all (fun k =>
      isZ (Poly.mul den (entryP V k.1 k.2) ++ pneg (rhsP nums Gs k.1 k.2)))

theorem eval_rhsP (x : Nat → ℝ) (nums : List Poly) (Gs : List Ent) (k1 k2 : Nat) (hl : nums.length = Gs.length) :
    Poly.eval x (rhsP nums Gs k1 k2) =
      ((List.zipWith (fun p G => Poly.eval x p * Poly.eval x (entryP G k1 k2)) nums Gs)).sum := by
  induction nums generalizing Gs with
  | nil => simp [rhsP, Poly.eval]
  | cons p nums ih =>
    cases Gs with
    | nil => simp at hl
    | cons G Gs =>
      simp only [List.length_cons, add_left_inj] at hl
      simp only [rhsP, List.zipWith_cons_cons, List.foldr_cons, List.sum_cons] at ih ⊢
      rw [Poly.eval_append, Poly.eval_mul, ih Gs hl]

theorem xs_nonneg (a s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) : ∀ i, 0 ≤ xs a s i := by
  intro i; unfold xs; split_ifs <;> linarith

/-- the domain n ≥ 1, W ≥ 2n - 1 is a = n - 1 ≥ 0, s = W - 2n + 1 ≥ 0 -/
theorem eval_domain (n W : ℝ) (p : Poly) :
    Poly.eval (xs n W) p = Poly.eval (xs (n - 1) (W - 2 * n + 1)) (substN p) := by
  rw [eval_substN]; congr 1; funext i; unfold xs; split_ifs <;> ring

theorem eval_pneg_nonneg (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) (p : Poly) (h : allNonneg (pneg p) = true) :
    Poly.eval x p ≤ 0 := by
  have := Poly.eval_nonneg x hx _ h; rw [eval_pneg] at this; linarith

/-- **signs on the domain**: den ≠ 0 and every num_i / den ≥ 0 for n ≥ 1, W ≥ 2n - 1 -/
theorem signOK_sound (den : Poly) (nums : List Poly) (h : signOK den nums = true) (n W : ℝ) (hn : 1 ≤ n)
    (hW : 2 * n - 1 ≤ W) :
    Poly.eval (xs n W) den ≠ 0 ∧ ∀ p ∈ nums, 0 ≤ Poly.eval (xs n W) p / Poly.eval (xs n W) den := by
  have hx := xs_nonneg (n - 1) (W - 2 * n + 1) (by linarith) (by linarith)
  simp only [signOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hd, hc⟩, hp⟩ | ⟨⟨hd, hc⟩, hp⟩
  · have e := eval_ge_constSum _ hx _ hd
    have hc' : (0 : ℝ) < constSum (substN den) := by exact_mod_cast hc
    have hpos : 0 < Poly.eval (xs n W) den := by rw [eval_domain]; linarith
    refine ⟨hpos.ne', fun p hpm => div_nonneg ?_ hpos.le⟩
    rw [eval_domain]; exact Poly.eval_nonneg _ hx _ (hp p hpm)
  · have e := eval_ge_constSum _ hx _ hd
    rw [eval_pneg] at e
    have hc' : (0 : ℝ) < constSum (pneg (substN den)) := by exact_mod_cast hc
    have hneg : Poly.eval (xs n W) den < 0 := by rw [eval_domain]; linarith
    refine ⟨hneg.ne, fun p hpm => div_nonneg_of_nonpos ?_ hneg.le⟩
    rw [eval_domain]; exact eval_pneg_nonneg _ hx _ (hp p hpm)

theorem zipWith_div (l1 : List Poly) (l2 : List Ent) (f : Poly → Ent → ℝ) (d : ℝ) :
    (List.zipWith (fun p G => f p G / d) l1 l2).sum = (List.zipWith f l1 l2).sum / d := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons p l1 ih => cases l2 with
    | nil => simp
    | cons G l2 => simp only [List.zipWith_cons_cons, List.sum_cons, ih]; ring

/-- **CONE-CERTIFICATE-SOUNDNESS (entrywise)**: on the domain, every entry of V is Σ_i (num_i/den) · (entry of G_i) -/
theorem cert_entry (V : Ent) (Gs : List Ent) (den : Poly) (nums : List Poly) (h : certOK V Gs den nums = true)
    (n W : ℝ) (hn : 1 ≤ n) (hW : 2 * n - 1 ≤ W) (x y : Nat) :
    ev V n W x y = (List.zipWith (fun p G => Poly.eval (xs n W) p / Poly.eval (xs n W) den * ev G n W x y) nums Gs).sum := by
  simp only [certOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hl, hs⟩, hk⟩ := h
  have hd := (signOK_sound den nums hs n W hn hW).1
  have key : Poly.eval (xs n W) den * ev V n W x y =
      (List.zipWith (fun p G => Poly.eval (xs n W) p * ev G n W x y) nums Gs).sum := by
    by_cases hm : (x, y) ∈ keysOf V ++ (Gs.map keysOf).flatten
    · have := isZ_sound (xs n W) _ (hk (x, y) hm)
      rw [Poly.eval_append, eval_pneg, Poly.eval_mul, eval_rhsP _ _ _ _ _ hl] at this
      unfold ev; linarith
    · have hV : (x, y) ∉ keysOf V := fun h' => hm (List.mem_append_left _ h')
      have hG : ∀ G ∈ Gs, (x, y) ∉ keysOf G := fun G hG h' =>
        hm (List.mem_append_right _ (List.mem_flatten.2 ⟨keysOf G, List.mem_map_of_mem hG, h'⟩))
      have e1 : ev V n W x y = 0 := by unfold ev; rw [entryP_nil_of V x y hV]; rfl
      have e2 : ∀ G ∈ Gs, ev G n W x y = 0 := by
        intro G hG'; unfold ev; rw [entryP_nil_of G x y (hG G hG')]; rfl
      rw [e1, mul_zero]
      symm; clear hk hs hl hm hV hG
      induction nums generalizing Gs with
      | nil => simp
      | cons p nums ih => cases Gs with
        | nil => simp
        | cons G Gs =>
          simp only [List.zipWith_cons_cons, List.sum_cons]
          rw [e2 G List.mem_cons_self, mul_zero, zero_add]
          exact ih Gs (fun G' h' => e2 G' (List.mem_cons_of_mem _ h'))
  have : (List.zipWith (fun p G => Poly.eval (xs n W) p / Poly.eval (xs n W) den * ev G n W x y) nums Gs).sum =
      (List.zipWith (fun p G => Poly.eval (xs n W) p * ev G n W x y) nums Gs).sum / Poly.eval (xs n W) den := by
    rw [← zipWith_div]; congr 1; congr 1; funext p G; ring
  rw [this, ← key]; field_simp

/-! ### cones of matrices and words (C3) -/

/-- M is a nonnegative combination of members of S -/
def InCone (S : Set Mat) (M : Mat) : Prop :=
  ∃ l : List (ℝ × Mat), (∀ q ∈ l, 0 ≤ q.1 ∧ q.2 ∈ S) ∧ M = (l.map (fun q => q.1 • q.2)).sum

theorem inCone_of_mem (S : Set Mat) (M : Mat) (h : M ∈ S) : InCone S M := ⟨[(1, M)], by simp [h], by simp⟩

theorem sum_smul_apply (l : List (ℝ × Mat)) (a b : Fin 20) : (l.map (fun q => q.1 • q.2)).sum a b = (l.map (fun q => q.1 * q.2 a b)).sum := by
  induction l with
  | nil => simp
  | cons q l ih => simp [ih]

theorem mul_sum_smul (A : Mat) (l : List (ℝ × Mat)) :
    A * (l.map (fun q => q.1 • q.2)).sum = (l.map (fun q => q.1 • (A * q.2))).sum := by
  induction l with
  | nil => simp
  | cons q l ih => simp [Matrix.mul_add, ih, Matrix.mul_smul]

/-- the product set S · T -/
def prodSet (S T : Set Mat) : Set Mat := {C | ∃ A ∈ S, ∃ B ∈ T, C = A * B}

theorem smul_sum_mul (c : ℝ) (A : Mat) (lb : List (ℝ × Mat)) :
    c • (lb.map (fun q => q.1 • (A * q.2))).sum = (lb.map (fun q => (c * q.1) • (A * q.2))).sum := by
  induction lb with
  | nil => simp
  | cons q lb ih => simp only [List.map_cons, List.sum_cons, smul_add, ih, smul_smul]

theorem sum_mul_sum_smul (la lb : List (ℝ × Mat)) :
    (la.map (fun q => q.1 • q.2)).sum * (lb.map (fun q => q.1 • q.2)).sum =
      ((la.flatMap (fun p => lb.map (fun q => (p.1 * q.1, p.2 * q.2)))).map (fun q => q.1 • q.2)).sum := by
  induction la with
  | nil => simp
  | cons p la ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.add_mul, List.flatMap_cons, List.map_append, List.sum_append, ih]
    congr 1
    rw [Matrix.smul_mul, mul_sum_smul, List.map_map, smul_sum_mul]
    rfl

/-- **products of cone members are in the cone of products** (multilinearity) -/
theorem inCone_mul (S T : Set Mat) (A B : Mat) (hA : InCone S A) (hB : InCone T B) : InCone (prodSet S T) (A * B) := by
  obtain ⟨la, ha, rfl⟩ := hA
  obtain ⟨lb, hb, rfl⟩ := hB
  refine ⟨la.flatMap (fun p => lb.map (fun q => (p.1 * q.1, p.2 * q.2))), ?_, sum_mul_sum_smul la lb⟩
  intro r hr
  obtain ⟨p, hp, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
  exact ⟨mul_nonneg (ha p hp).1 (hb q hq).1, p.2, (ha p hp).2, q.2, (hb q hq).2, rfl⟩

theorem inCone_mono (S T : Set Mat) (hST : S ⊆ T) (M : Mat) (h : InCone S M) : InCone T M := by
  obtain ⟨l, hl, rfl⟩ := h
  exact ⟨l, fun q hq => ⟨(hl q hq).1, hST (hl q hq).2⟩, rfl⟩

/-- the generator words of length k -/
def wordSet (S : Set Mat) : ℕ → Set Mat
  | 0 => {1}
  | k + 1 => prodSet S (wordSet S k)

/-- **GENERATOR-WORD-REDUCTION**: a word of letters, each a nonnegative combination of generators, is a nonnegative
combination of generator words of the same length -/
theorem word_inCone (S : Set Mat) : ∀ w : List Mat, (∀ M ∈ w, InCone S M) → InCone (wordSet S w.length) w.prod
  | [], _ => inCone_of_mem _ _ (by simp [wordSet])
  | M :: w, h => by
    simp only [List.prod_cons, List.length_cons, wordSet]
    exact inCone_mul _ _ _ _ (h M List.mem_cons_self) (word_inCone S w (fun M' h' => h M' (List.mem_cons_of_mem _ h')))

/-- **nonnegativity passes from the generator words to every word**: an entry nonnegative on all members of T is
nonnegative on every member of the cone of T -/
theorem entry_nonneg_of_inCone (T : Set Mat) (M : Mat) (hM : InCone T M) (a b : Fin 20) (hT : ∀ G ∈ T, 0 ≤ G a b) :
    0 ≤ M a b := by
  obtain ⟨l, hl, rfl⟩ := hM
  rw [sum_smul_apply]
  apply List.sum_nonneg
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
  exact mul_nonneg (hl q hq).1 (hT q.2 (hl q hq).2)

/-! ### the U-cone lemma (C4) -/

/-- F(s_f, s_U) = s_f - h(-s_U) -/
noncomputable def Fu (H : Finset Row) (hH : H.Nonempty) (v : ℝ × Row) : ℝ := v.1 - h H hH (-v.2)

theorem h_zero (H : Finset Row) (hH : H.Nonempty) : h H hH 0 = 0 := by
  have := h_smul H hH 0 le_rfl 0; simp at this; linarith

theorem Fu_smul (H : Finset Row) (hH : H.Nonempty) (c : ℝ) (hc : 0 ≤ c) (v : ℝ × Row) :
    Fu H hH (c • v) = c * Fu H hH v := by
  unfold Fu
  have : -(c • v).2 = c • (-v.2) := by simp
  rw [this, h_smul H hH c hc]; simp; ring

theorem Fu_add (H : Finset Row) (hH : H.Nonempty) (v w : ℝ × Row) : Fu H hH v + Fu H hH w ≤ Fu H hH (v + w) := by
  unfold Fu
  have : -(v + w).2 = -v.2 + -w.2 := by simp; abel
  rw [this]; have := h_add_le H hH (-v.2) (-w.2); simp; linarith

/-- **U-CONE-LEMMA**: a nonnegative combination of parts with F ≥ 0, plus a nonnegative multiple of e_f, has F ≥ 0 -/
theorem ucone (H : Finset Row) (hH : H.Nonempty) (l : List (ℝ × (ℝ × Row))) (hl : ∀ q ∈ l, 0 ≤ q.1 ∧ 0 ≤ Fu H hH q.2)
    (μ : ℝ) (hμ : 0 ≤ μ) : 0 ≤ Fu H hH ((l.map (fun q => q.1 • q.2)).sum + μ • ((1 : ℝ), (0 : Row))) := by
  have hef : 0 ≤ Fu H hH (μ • ((1 : ℝ), (0 : Row))) := by
    rw [Fu_smul H hH μ hμ]; unfold Fu; simp [h_zero]; linarith
  have hsum : 0 ≤ Fu H hH (l.map (fun q => q.1 • q.2)).sum := by
    induction l with
    | nil => unfold Fu; simp [h_zero]
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := Fu_add H hH (q.1 • q.2) (l.map (fun q => q.1 • q.2)).sum
      have h2 := Fu_smul H hH q.1 (hl q List.mem_cons_self).1 q.2
      have h3 := ih (fun q' h' => hl q' (List.mem_cons_of_mem _ h'))
      have h4 := mul_nonneg (hl q List.mem_cons_self).1 (hl q List.mem_cons_self).2
      linarith
  linarith [Fu_add H hH (l.map (fun q => q.1 • q.2)).sum (μ • ((1 : ℝ), (0 : Row)))]

/-! ### the domain of the cone certificates on an actual path (C5) -/

/-- β_i ≥ 2 n_i -/
theorem beta_ge (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (L i : ℕ) : 2 * n i ≤ EL.Path.beta n L i := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hc := (EL.Path.cd_bounds n hn i).1
  have hd := EL.Path.d_nonneg n hn i
  have hM := EL.Path.prI_ge_one n h0 (i + 1) L
  have hP := EL.Path.prI_ge_one n h0 (i + 1) (L + 1)
  have hs : 0 ≤ ∑ j ∈ Finset.Ico (i + 1) L, n j * (if j % 2 = (L - 1) % 2 then EL.Path.P n L (j + 1) else EL.Path.M n L j) := by
    apply Finset.sum_nonneg; intro j _
    apply mul_nonneg (h0 j); split_ifs
    · exact le_trans zero_le_one (EL.Path.prI_ge_one n h0 _ _)
    · exact le_trans zero_le_one (EL.Path.prI_ge_one n h0 _ _)
  unfold EL.Path.beta
  have hL := hn L; have hi := hn i
  have : 1 * 1 * 3 ≤ EL.Path.c n i * EL.Path.M n L i * (n L + 2) := by
    unfold EL.Path.M; apply mul_le_mul (mul_le_mul hc hM zero_le_one (by linarith)) (by linarith) (by norm_num) (by positivity)
  have : 0 ≤ 2 * EL.Path.d n i * EL.Path.P n L (i + 1) := by unfold EL.Path.P; positivity
  nlinarith

/-- **GENERATOR-DOMAIN**: W ≥ W* gives W ≥ 2 n_t - 1 for every tier t ≤ L = m + 3 (independent of H1) -/
theorem generator_domain (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : EL.Path.WstarT n (m + 4) ≤ W) :
    ∀ t ≤ m + 3, 2 * n t - 1 ≤ W := by
  intro t ht
  rcases Nat.lt_or_ge t (m + 3) with h | h
  · have hb : EL.Path.beta n (m + 3) t ≤ W + 1 := by
      unfold EL.Path.WstarT at hW; rw [show m + 4 - 1 = m + 3 by omega] at hW
      split_ifs at hW with hT
      · exact ((EL.Path.wstar_bounds n m hn W hW).1 t h).1
      · have hm : Even m := by
          rcases Nat.even_or_odd m with h' | h'
          · exact h'
          · exfalso; obtain ⟨k, rfl⟩ := h'; exact hT ⟨k + 2, by ring⟩
        exact ((EL.Path.wstar_bounds_even n m hn hm W hW).1 t h).1
    linarith [beta_ge n hn (m + 3) t]
  · have ht' : t = m + 3 := by omega
    subst ht'
    have hS := (EL.Path.S89_all n m hn W hW).1
    have hP := (EL.Path.XZ_bounds n hn m).1
    have ha := hn (m + 1); have hb := hn (m + 2); have hc := hn (m + 3)
    have h2 : (n (m + 3) + 2) * 2 ≤ (n (m + 3) + 2) * (n (m + 1) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : (n (m + 3) + 2) * (n (m + 1) + 1) ≤ n (m + 2) * ((n (m + 3) + 2) * (n (m + 1) + 1)) :=
      le_mul_of_one_le_left (by positivity) hb
    have e1 : (n (m + 3) + 2) * 2 ≤ n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) := by
      have : n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) = n (m + 2) * ((n (m + 3) + 2) * (n (m + 1) + 1)) := by ring
      linarith
    have e2 : (n (m + 3) + 2) * 2 * 2 ≤ n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) * EL.Path.PiT n m := by
      have := mul_le_mul e1 hP (by norm_num) (by positivity); linarith
    have e3 : 0 ≤ n (m + 2) * n (m + 3) := by positivity
    linarith

/-! ### the pilot certificates (C6) -/

def letterOf (typ i : Nat) : Ent := (match typ with | 0 => TierDB.firstL | 1 => TierDB.midL | _ => TierDB.lastL).getD i []
def gensOf (typ : Nat) : List Nat := match typ with | 0 => ConeData.firstGens | 1 => ConeData.midGens | _ => ConeData.lastGens

def pilotOK (c : ConeData.CertData) : Bool :=
  certOK (letterOf c.typ c.letter) (c.support.map (letterOf c.typ)) (decodeP c.den) (c.nums.map decodeP) &&
    c.support.all (fun g => (gensOf c.typ).contains g) && !((gensOf c.typ).contains c.letter)

/-- **CONE-CERTIFICATE-PILOT**: the pilot certificates hold, against the stored letters, with generator supports -/
theorem pilot_ok : ConeData.pilot.all pilotOK = true := by decide +kernel

/-- the 392 generators: 33 / 282 / 77, distinct, and the certificates cover the others (counts) -/
theorem gens_count : ConeData.firstGens.length = 33 ∧ ConeData.midGens.length = 282 ∧ ConeData.lastGens.length = 77 ∧
    ConeData.firstGens.Nodup ∧ ConeData.midGens.Nodup ∧ ConeData.lastGens.Nodup := by decide +kernel

theorem mem_zipWith_iff {α β γ : Type*} (f : α → β → γ) : ∀ (l1 : List α) (l2 : List β) (q : γ),
    q ∈ List.zipWith f l1 l2 → ∃ a ∈ l1, ∃ b ∈ l2, q = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l1, b :: l2, q, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
    · obtain ⟨a', ha', b', hb', rfl⟩ := mem_zipWith_iff f l1 l2 q h
      exact ⟨a', List.mem_cons_of_mem _ ha', b', List.mem_cons_of_mem _ hb', rfl⟩

/-- **CONE-CERTIFICATE-SOUNDNESS**: a checked certificate puts V in the cone of its support, as real 20 × 20
matrices, on the whole domain n ≥ 1, W ≥ 2n - 1 -/
theorem cert_inCone (V : Ent) (Gs : List Ent) (den : Poly) (nums : List Poly) (h : certOK V Gs den nums = true)
    (n W : ℝ) (hn : 1 ≤ n) (hW : 2 * n - 1 ≤ W) : InCone {G | ∃ g ∈ Gs, G = mat g n W} (mat V n W) := by
  have hs := signOK_sound den nums (by simp only [certOK, Bool.and_eq_true] at h; exact h.1.2) n W hn hW
  refine ⟨List.zipWith (fun p G => (Poly.eval (xs n W) p / Poly.eval (xs n W) den, mat G n W)) nums Gs, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, G, hG, rfl⟩ := mem_zipWith_iff _ nums Gs q hq
    exact ⟨hs.2 p hp, G, hG, rfl⟩
  · ext x y
    rw [sum_smul_apply, List.map_zipWith]
    exact cert_entry V Gs den nums h n W hn hW x y

/-- for every pilot certificate: on the domain the letter is a nonnegative combination of generators (as 20 × 20 real
matrices) -/
theorem pilot_inCone (c : ConeData.CertData) (hc : c ∈ ConeData.pilot) (n W : ℝ) (hn : 1 ≤ n) (hW : 2 * n - 1 ≤ W) :
    InCone {G | ∃ g ∈ gensOf c.typ, G = mat (letterOf c.typ g) n W} (mat (letterOf c.typ c.letter) n W) := by
  have h := List.all_eq_true.1 pilot_ok c hc
  simp only [pilotOK, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨hcert, hsup⟩, -⟩ := h
  refine inCone_mono _ _ ?_ _ (cert_inCone _ _ _ _ hcert n W hn hW)
  rintro G ⟨g, hg, rfl⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
  exact ⟨i, by simpa using hsup i hi, rfl⟩

end EL.Cone
