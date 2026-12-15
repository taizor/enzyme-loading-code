/-
  Phase 08 (A3–A6): the glue of Lemma S55 for the local letters.

  * `bounds_of_mon`: for every local monomial the column choices satisfy the key invariant (≤ 4 columns, rows of degree
    ≤ 1 in the allowed variables), so `symLetter_sem` applies: the symbolic letter evaluates to the real letter;
  * slots: slot s ≤ 4 holds the variables 2 + 2s, 3 + 2s (y_{s,0}, y_{s,1}; slot 4 = κ); `place` writes block values;
  * `slot_degree`: every term of every symbolic letter has degree ≤ 1 in every slot (from `block_affine`);
  * `rMat_blockAffine`: the real letter is affine in every slot (Hull.BlockAffine, matrix valued);
  * `vertex_value`: at a vertex of the slots the real letter is the matrix of a generated vertex letter (the corner
    substitution is sound: `kEval_substPoly`, `kEval_unpack`; the used blocks cover every occurring variable);
  * `S55_local`: if every position block lies in n·Δ₁ (n ≥ 1, W ≥ 2n − 1), the real letter is in the generator cone;
  * `S55_translate`: the first and middle letters depend on y − κ only; the last letter is invariant under the
    translation of all positions (`last_translation` evaluated);
  * `S55_word`: products of such letters are in the word cone, with nonnegative entries.
-/
import EnzymeLoadingLean.LetterSem
import EnzymeLoadingLean.LetterGenCheck
import EnzymeLoadingLean.Hull

namespace EL.LGen
open EL EL.S88 EL.Deriv EL.Cone

/-! ### facts about the monomials (kernel checks on the enumeration only) -/

def monShape (t : Nat) : Bool :=
  (monomials t).all (fun vl => vl.length ≤ 4 && powSum vl ≤ 4 && vl.all (fun q => 1 ≤ q.2 && q.2 ≤ 2 && q.1 ≤ 6))

theorem mon_shape : monShape 0 = true ∧ monShape 1 = true ∧ monShape 2 = true := by decide +kernel

theorem mon_facts (t : Nat) (ht : t < 3) (vl : List (Nat × Nat)) (hvl : vl ∈ monomials t) :
    vl.length ≤ 4 ∧ powSum vl ≤ 4 ∧ ∀ q ∈ vl, 1 ≤ q.2 ∧ q.2 ≤ 2 ∧ q.1 ≤ 6 := by
  have h : monShape t = true := by interval_cases t; exacts [mon_shape.1, mon_shape.2.1, mon_shape.2.2]
  have := List.all_eq_true.1 h vl hvl
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact ⟨this.1.1, this.1.2, fun q hq => ⟨(this.2 q hq).1.1, (this.2 q hq).1.2, (this.2 q hq).2⟩⟩

theorem mem_groups (typ : Nat) (vl : List (Nat × Nat)) (g : List Nat) :
    g ∈ groups typ vl ↔ (∃ q ∈ vl.zipIdx, q.1.1 ≤ 3 ∧ g = (List.range (if typ = 0 then 1 else 2)).map (yv q.2)) ∨
      (typ ≠ 2 ∧ g = (List.range (if typ = 0 then 1 else 2)).map kv) := by
  unfold groups
  simp only [List.mem_append, List.mem_filterMap]
  constructor
  · rintro (⟨q, hq, h⟩ | h)
    · by_cases h3 : q.1.1 ≤ 3
      · rw [if_pos h3, Option.some.injEq] at h; exact Or.inl ⟨q, hq, h3, h.symm⟩
      · rw [if_neg h3] at h; simp at h
    · by_cases h2 : typ = 2
      · rw [if_pos h2] at h; simp at h
      · rw [if_neg h2, List.mem_singleton] at h; exact Or.inr ⟨h2, h⟩
  · rintro (⟨q, hq, h3, rfl⟩ | ⟨h2, rfl⟩)
    · exact Or.inl ⟨q, hq, by rw [if_pos h3]⟩
    · exact Or.inr (by rw [if_neg h2]; exact List.mem_singleton_self _)

theorem bounds_of_mon (t : Nat) (ht : t < 3) (vl : List (Nat × Nat)) (hvl : vl ∈ monomials t) (sh : Bool) :
    ChoiceBounds (allowedVars t vl sh) t vl sh := by
  obtain ⟨hlen, hpow, hq⟩ := mon_facts t ht vl hvl
  intro ch hch
  obtain ⟨hl, hc⟩ := choices_struct t vl sh ch hch (fun q h => ⟨(hq q h).1, (hq q h).2.1⟩)
  have hcols : ∀ c ∈ ch, (∀ u ∈ c.row, PG (allowedVars t vl sh) 1 u.2) ∧ c.fac ≤ 1 := by
    intro c hcc
    obtain ⟨q, hqz, hcq⟩ := hc c hcc
    have hq1 := hq q.1 (List.fst_mem_of_mem_zipIdx hqz)
    have hi : q.2 < 4 := by have := List.snd_lt_of_mem_zipIdx hqz; omega
    refine cols_rows _ t q.1.1 q.2 sh hq1.2.2 ?_ ?_ ?_ c hcq
    · intro hk3 r hr
      refine ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatten.2 ⟨_, (mem_groups t vl _).2
        (Or.inl ⟨q, hqz, hk3, rfl⟩), List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩)), ?_⟩
      unfold yv NV; split_ifs at hr <;> omega
    · intro h2 r hr
      refine ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatten.2 ⟨_, (mem_groups t vl _).2
          (Or.inr ⟨h2, rfl⟩), List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩)), ?_⟩
      unfold kv NV; split_ifs at hr <;> omega
    · intro hs r hr
      refine ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [hs]; omega)), by unfold NV; omega⟩
  refine ⟨by omega, ?_, fun c hcc => (hcols c hcc).1⟩
  have : ∀ ch' : List Col, (∀ c ∈ ch', c.fac ≤ 1) → facSum ch' ≤ ch'.length := by
    intro ch' h'
    induction ch' with
    | nil => simp [facSum]
    | cons c ch' ih =>
      simp only [facSum, List.foldr, List.length_cons] at ih ⊢
      have := h' c List.mem_cons_self; have := ih (fun c' hc' => h' c' (List.mem_cons_of_mem _ hc')); omega
  have := this ch (fun c hcc => (hcols c hcc).2); omega

/-! ### which group a variable belongs to -/

theorem allowed_var (t : Nat) (vl : List (Nat × Nat)) (hlen : vl.length ≤ 4) (v : Nat) (hv : v ∈ allowedVars t vl false) :
    v = 1 ∨ ∃ i j, j < (if t = 0 then 1 else 2) ∧ v = 2 + 2 * i + j ∧ i ≤ 4 ∧
      (List.range (if t = 0 then 1 else 2)).map (yv i) ∈ groups t vl := by
  unfold allowedVars at hv
  simp only [List.mem_cons, Bool.false_eq_true, ite_false, List.append_nil, List.mem_flatten] at hv
  rcases hv with h | ⟨g, hg, hvg⟩
  · exact Or.inl h
  · right
    rcases (mem_groups t vl g).1 hg with ⟨q, hq, h3, rfl⟩ | ⟨h2, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hvg
      have := List.snd_lt_of_mem_zipIdx hq
      exact ⟨q.2, j, List.mem_range.1 hj, rfl, by omega, (mem_groups t vl _).2 (Or.inl ⟨q, hq, h3, rfl⟩)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hvg
      refine ⟨4, j, List.mem_range.1 hj, by unfold kv; omega, le_rfl, ?_⟩
      have : (List.range (if t = 0 then 1 else 2)).map (yv 4) = (List.range (if t = 0 then 1 else 2)).map kv := by
        apply List.map_congr_left; intro j _; unfold yv kv; omega
      rw [this]; exact (mem_groups t vl _).2 (Or.inr ⟨h2, rfl⟩)

theorem dig_high (k v : Nat) (hk : k / 16 ^ NV = 0) (hv : NV ≤ v) : dig k v = 0 := by
  unfold dig
  have : k / 16 ^ v = 0 := by
    rw [Nat.div_eq_zero_iff] at hk ⊢
    rcases hk with h | h
    · simp at h
    · right; exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hv)
  rw [this]

/-- **degree ≤ 1 in every slot** for every term of every symbolic letter of a local monomial -/
theorem slot_degree (t : Nat) (ht : t < 3) (vl : List (Nat × Nat)) (hvl : vl ∈ monomials t)
    (e : Nat × Nat × KPoly) (he : e ∈ symLetter t vl) (tm : Int × Nat) (htm : tm ∈ e.2.2) (s : Nat) :
    dig tm.2 (2 + 2 * s) + dig tm.2 (3 + 2 * s) ≤ 1 := by
  have hlen := (mon_facts t ht vl hvl).1
  have hG : Good (allowedVars t vl false) 8 tm.2 :=
    (symLetter_sem (fun _ => 0) _ (List.mem_cons_self) t vl false (bounds_of_mon t ht vl hvl false)).2 e he tm htm
  have haff := List.all_eq_true.1 (block_affine t ht) vl hvl
  unfold affOK at haff
  have hdeg : ∀ g ∈ groups t vl, degIn g tm.2 ≤ 1 := by
    intro g hg
    have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 haff g hg) e he) tm htm
    simpa using this
  -- a variable with a digit is an allowed variable
  have hvar : ∀ v, dig tm.2 v ≠ 0 → v ∈ allowedVars t vl false := by
    intro v hv
    by_contra hS
    rcases Nat.lt_or_ge v NV with h | h
    · exact hv (hG.2.2 v h hS)
    · exact hv (dig_high _ _ hG.1 h)
  by_cases h0 : dig tm.2 (2 + 2 * s) = 0 ∧ dig tm.2 (3 + 2 * s) = 0
  · omega
  · -- one of the two variables occurs: it lies in the group of slot s
    have hex : ∃ j, j < 2 ∧ dig tm.2 (2 + 2 * s + j) ≠ 0 := by
      by_cases ha : dig tm.2 (2 + 2 * s) = 0
      · have hb : ¬ dig tm.2 (3 + 2 * s) = 0 := fun hb => h0 ⟨ha, hb⟩
        refine ⟨1, by omega, ?_⟩
        rwa [show 2 + 2 * s + 1 = 3 + 2 * s by omega]
      · exact ⟨0, by omega, by simpa using ha⟩
    obtain ⟨j, hj, hjv⟩ := hex
    rcases allowed_var t vl hlen _ (hvar _ hjv) with h1 | ⟨i, j', hj', hv, hi, hg⟩
    · omega
    · have hj2 : j' < 2 := by split_ifs at hj' <;> omega
      have his : i = s := by omega
      subst his
      have hd := hdeg _ hg
      unfold degIn at hd
      by_cases ht0 : t = 0
      · -- first tier: the group is [y_{i,0}]; y_{i,1} is not allowed
        simp only [ht0, if_true, List.range_one, List.map_cons, List.map_nil, List.foldr] at hd
        have h3 : dig tm.2 (3 + 2 * i) = 0 := by
          by_contra hne
          rcases allowed_var t vl hlen _ (hvar _ hne) with h1 | ⟨i', j'', hj'', hv', -, -⟩
          · omega
          · have : j'' < 1 := by rw [if_pos ht0] at hj''; exact hj''
            omega
        unfold yv at hd; simp only [Nat.add_zero] at hd; omega
      · simp only [ht0, if_false, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
          List.foldr, List.singleton_append] at hd
        unfold yv at hd
        have : 2 + 2 * i + 1 = 3 + 2 * i := by omega
        rw [this] at hd; omega

/-! ### slots and the block values -/

/-- write the block values: slot s ≤ 4 holds the variables 2 + 2s (first coordinate) and 3 + 2s (second) -/
def place (x : Nat → ℝ) (B : Nat → EL.Support.Row) (v : Nat) : ℝ :=
  if 2 ≤ v ∧ v < 12 then (if v % 2 = 0 then (B ((v - 2) / 2)).1 else (B ((v - 2) / 2)).2) else x v

/-- the real letter as a matrix -/
noncomputable def rMat (t : Nat) (vl : List (Nat × Nat)) (x : Nat → ℝ) : Matrix (Fin 20) (Fin 20) ℝ :=
  fun a b => rLetter t vl false x a.val b.val

theorem place_other (x : Nat → ℝ) (B : Nat → EL.Support.Row) (s : Nat) (r : EL.Support.Row) (v : Nat)
    (hv : v ≠ 2 + 2 * s ∧ v ≠ 3 + 2 * s) : place x (Function.update B s r) v = place x B v := by
  unfold place
  split_ifs with h1 h2 <;> try rfl
  all_goals rw [Function.update_of_ne (by omega)]

theorem place_a (x : Nat → ℝ) (B : Nat → EL.Support.Row) (s : Nat) (hs : s ≤ 4) : place x B (2 + 2 * s) = (B s).1 := by
  unfold place; rw [if_pos (by omega), if_pos (by omega)]; congr 2; omega

theorem place_b (x : Nat → ℝ) (B : Nat → EL.Support.Row) (s : Nat) (hs : s ≤ 4) : place x B (3 + 2 * s) = (B s).2 := by
  unfold place; rw [if_pos (by omega), if_neg (by omega)]; congr 2; omega

theorem place_low (x : Nat → ℝ) (B : Nat → EL.Support.Row) (v : Nat) (hv : v < 2) : place x B v = x v := by
  unfold place; rw [if_neg (by omega)]

theorem prod_split (f : Nat → ℝ) (a b : Nat) (hab : a ≠ b) (ha : a < NV) (hb : b < NV) :
    ∏ v ∈ Finset.range NV, f v = (∏ v ∈ ((Finset.range NV).erase a).erase b, f v) * f a * f b := by
  rw [← Finset.mul_prod_erase _ f (Finset.mem_range.2 ha),
    ← Finset.mul_prod_erase _ f (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_range.2 hb⟩)]
  ring

theorem sum_smul_fst (w : List (ℝ × EL.Support.Row)) :
    ((w.map (fun q : ℝ × EL.Support.Row => q.1 • q.2)).sum).1 = (w.map (fun q : ℝ × EL.Support.Row => q.1 * q.2.1)).sum := by
  induction w with
  | nil => simp
  | cons q w ih => simp [ih]

theorem sum_smul_snd (w : List (ℝ × EL.Support.Row)) :
    ((w.map (fun q : ℝ × EL.Support.Row => q.1 • q.2)).sum).2 = (w.map (fun q : ℝ × EL.Support.Row => q.1 * q.2.2)).sum := by
  induction w with
  | nil => simp
  | cons q w ih => simp [ih]

/-- one key is affine in slot s when its degree there is ≤ 1 -/
theorem keyEval_slot (x : Nat → ℝ) (B : Nat → EL.Support.Row) (s : Nat) (hs : s ≤ 4) (k : Nat)
    (hdeg : dig k (2 + 2 * s) + dig k (3 + 2 * s) ≤ 1) (w : List (ℝ × EL.Support.Row)) (hw : (w.map Prod.fst).sum = 1) :
    keyEval (place x (Function.update B s (w.map (fun q => q.1 • q.2)).sum)) k =
      (w.map (fun q => q.1 * keyEval (place x (Function.update B s q.2)) k)).sum := by
  have ha : 2 + 2 * s < NV := by unfold NV; omega
  have hb : 3 + 2 * s < NV := by unfold NV; omega
  have key : ∀ r : EL.Support.Row, keyEval (place x (Function.update B s r)) k =
      (∏ v ∈ ((Finset.range NV).erase (2 + 2 * s)).erase (3 + 2 * s), place x B v ^ dig k v) *
        r.1 ^ dig k (2 + 2 * s) * r.2 ^ dig k (3 + 2 * s) := by
    intro r
    unfold keyEval
    rw [prod_split _ _ _ (by omega) ha hb, place_a _ _ _ hs, place_b _ _ _ hs, Function.update_self]
    congr 2
    apply Finset.prod_congr rfl; intro v hv
    simp only [Finset.mem_erase] at hv
    rw [place_other _ _ _ _ _ ⟨hv.2.1, hv.1⟩]
  rw [key]
  simp only [key]
  set C := ∏ v ∈ ((Finset.range NV).erase (2 + 2 * s)).erase (3 + 2 * s), place x B v ^ dig k v
  have hfst := sum_smul_fst w
  have hsnd := sum_smul_snd w
  rcases (show (dig k (2 + 2 * s) = 0 ∧ dig k (3 + 2 * s) = 0) ∨ (dig k (2 + 2 * s) = 1 ∧ dig k (3 + 2 * s) = 0) ∨
      (dig k (2 + 2 * s) = 0 ∧ dig k (3 + 2 * s) = 1) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; simp only [pow_zero, mul_one]
    rw [List.sum_map_mul_right, hw, one_mul]
  · rw [h1, h2]; simp only [pow_zero, mul_one, pow_one]; rw [hfst]
    rw [← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro q _; ring
  · rw [h1, h2]; simp only [pow_zero, mul_one, pow_one]; rw [hsnd]
    rw [← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro q _; ring

theorem kEval_slot (x : Nat → ℝ) (B : Nat → EL.Support.Row) (s : Nat) (hs : s ≤ 4) (p : KPoly)
    (hdeg : ∀ tm ∈ p, dig tm.2 (2 + 2 * s) + dig tm.2 (3 + 2 * s) ≤ 1) (w : List (ℝ × EL.Support.Row))
    (hw : (w.map Prod.fst).sum = 1) :
    kEval (place x (Function.update B s (w.map (fun q => q.1 • q.2)).sum)) p =
      (w.map (fun q => q.1 * kEval (place x (Function.update B s q.2)) p)).sum := by
  induction p with
  | nil => simp [kEval_nil]
  | cons tm p ih =>
    rw [kEval_cons, keyEval_slot x B s hs tm.2 (hdeg tm List.mem_cons_self) w hw,
      ih (fun tm' h => hdeg tm' (List.mem_cons_of_mem _ h))]
    simp only [kEval_cons]
    rw [← List.sum_map_mul_left, ← List.sum_map_add]; congr 1; apply List.map_congr_left; intro q _; ring

theorem kEntry_slot (x : Nat → ℝ) (B : Nat → EL.Support.Row) (s : Nat) (hs : s ≤ 4) (L : List (Nat × Nat × KPoly))
    (hdeg : ∀ e ∈ L, ∀ tm ∈ e.2.2, dig tm.2 (2 + 2 * s) + dig tm.2 (3 + 2 * s) ≤ 1) (w : List (ℝ × EL.Support.Row))
    (hw : (w.map Prod.fst).sum = 1) (a b : Nat) :
    kEntry (place x (Function.update B s (w.map (fun q => q.1 • q.2)).sum)) L a b =
      (w.map (fun q => q.1 * kEntry (place x (Function.update B s q.2)) L a b)).sum := by
  unfold kEntry
  induction L with
  | nil => simp
  | cons e L ih =>
    have ih' := ih (fun e' h => hdeg e' (List.mem_cons_of_mem _ h))
    rw [List.filter_cons]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]
      rw [kEval_slot x B s hs e.2.2 (hdeg e List.mem_cons_self) w hw, ih', ← List.sum_map_add]
      congr 1; apply List.map_congr_left; intro q _; ring
    · rw [ih']

theorem sum_smul_matrix {α : Type*} (w : List α) (c : α → ℝ) (M : α → Matrix (Fin 20) (Fin 20) ℝ) (a b : Fin 20) :
    (w.map (fun q => c q • M q)).sum a b = (w.map (fun q => c q * M q a b)).sum := by
  induction w with
  | nil => simp
  | cons q w ih => simp [ih]

/-- **the real letter is affine in every slot** -/
theorem rMat_blockAffine (t : Nat) (ht : t < 3) (vl : List (Nat × Nat)) (hvl : vl ∈ monomials t) (x : Nat → ℝ) :
    EL.Hull.BlockAffine (fun B => rMat t vl (place x B)) := by
  intro j B w hw
  funext a b
  show rMat t vl (place x (Function.update B j (w.map (fun q => q.1 • q.2)).sum)) a b =
    (w.map (fun q => q.1 • rMat t vl (place x (Function.update B j q.2)))).sum a b
  rw [sum_smul_matrix]
  simp only [rMat]
  have hsem := fun y => (symLetter_sem y _ List.mem_cons_self t vl false (bounds_of_mon t ht vl hvl false)).1
  by_cases hj : j ≤ 4
  · rw [← hsem _ a b b.2]
    rw [kEntry_slot x B j hj _ (fun e he tm htm => slot_degree t ht vl hvl e he tm htm j) w hw]
    congr 1; apply List.map_congr_left; intro q _; rw [hsem _ a b b.2]
  · -- slots ≥ 5 hold no variable
    have hp : ∀ r, place x (Function.update B j r) = place x B := by
      intro r; funext v; unfold place; split_ifs <;> try rfl
      all_goals rw [Function.update_of_ne (by omega)]
    simp only [hp]
    rw [List.sum_map_mul_right, hw, one_mul]

/-! ### the vertices -/

theorem keyEval_congr (y y' : Nat → ℝ) (k : Nat) (h : ∀ v < NV, dig k v ≠ 0 → y v = y' v) :
    keyEval y k = keyEval y' k := by
  unfold keyEval; apply Finset.prod_congr rfl; intro v hv
  by_cases hd : dig k v = 0
  · rw [hd]; simp
  · rw [h v (Finset.mem_range.1 hv) hd]

theorem kEntry_congr (y y' : Nat → ℝ) (L : List (Nat × Nat × KPoly))
    (h : ∀ e ∈ L, ∀ tm ∈ e.2.2, ∀ v < NV, dig tm.2 v ≠ 0 → y v = y' v) (a b : Nat) :
    kEntry y L a b = kEntry y' L a b := by
  unfold kEntry; congr 1; apply List.map_congr_left; intro e he
  have he' := (List.mem_filter.1 he).1
  unfold kEval; congr 1; apply List.map_congr_left; intro tm htm
  rw [keyEval_congr y y' tm.2 (h e he' tm htm)]

/-- evaluating a vertex letter = evaluating the symbolic letter at the substituted point -/
theorem vertexLetter_eval (n W : ℝ) (asg : List (Nat × Nat)) (hA : AsgOK asg) (S : List Nat) (h0S : 0 ∉ S)
    (L : List (Nat × Nat × KPoly)) (hL : ∀ e ∈ L, PG S 8 e.2.2)
    (hcov : ∀ e ∈ L, ∀ tm ∈ e.2.2, ∀ v < NV, 2 ≤ v → dig tm.2 v ≠ 0 → ∃ c, (v, c) ∈ asg) (a b : Nat) :
    Poly.eval (xs n W) (gEntry (vertexLetter asg L) a b) = kEntry (substVal (xs n W) asg) L a b := by
  have hsub : ∀ e ∈ L, kEval (substVal (xs n W) asg) e.2.2 = kEval (xs n W) (substPoly asg e.2.2) ∧
      ∀ t ∈ substPoly asg e.2.2, NW t.2 := fun e he =>
    kEval_substPoly (xs n W) asg hA S 8 (by norm_num) e.2.2 (hL e he)
      (fun t ht => (hL e he t ht).2.2 0 (by unfold NV; norm_num) h0S) (hcov e he)
  induction L with
  | nil => simp [vertexLetter, gEntry, Poly.eval, kEntry]
  | cons e L ih =>
    have ih' := ih (fun e' h => hL e' (List.mem_cons_of_mem _ h)) (fun e' h => hcov e' (List.mem_cons_of_mem _ h))
      (fun e' h => hsub e' (List.mem_cons_of_mem _ h))
    obtain ⟨hs1, hs2⟩ := hsub e List.mem_cons_self
    unfold kEntry at ih' ⊢
    rw [List.filter_cons]
    unfold vertexLetter at ih' ⊢
    rw [List.filterMap_cons]
    by_cases hemp : (substPoly asg e.2.2).isEmpty = true
    · have hz : kEval (substVal (xs n W) asg) e.2.2 = 0 := by rw [hs1, List.isEmpty_iff.1 hemp]; rfl
      simp only [hemp, ite_true]
      rw [ih']
      split_ifs <;> simp [hz]
    · simp only [hemp, Bool.false_eq_true, ite_false]
      unfold gEntry at ih' ⊢
      simp only [List.foldr]
      by_cases hk : (e.1 == a && e.2.1 == b) = true
      · rw [if_pos hk, if_pos hk, Poly.eval_append, ih', kEval_unpack _ _ hs2, ← hs1]
        simp
      · rw [if_neg hk, if_neg hk, ih']

/-- the corner of a slot value (n ≥ 1): (n,0) ↦ [1,0], (0,n) ↦ [0,1], else [0,0] (first tier: one coordinate) -/
noncomputable def cornerOf (t : Nat) (n : ℝ) (r : EL.Support.Row) : List Nat :=
  if r = (n, 0) then (if t = 0 then [1] else [1, 0]) else if r = (0, n) then (if t = 0 then [0] else [0, 1])
  else (if t = 0 then [0] else [0, 0])

def slotOf (g : List Nat) : Nat := (g.headD 0 - 2) / 2

noncomputable def asgOf (t : Nat) (n : ℝ) (B : Nat → EL.Support.Row) (us : List (List Nat)) : List (Nat × Nat) :=
  (us.zip (us.map (fun g => cornerOf t n (B (slotOf g))))).flatMap (fun q => q.1.zip q.2)

def groupShape (t : Nat) : Bool :=
  (monomials t).all (fun vl => (groups t vl).flatten.Nodup && (groups t vl).all (fun g => g.length == (if t = 0 then 1 else 2)))

theorem group_shape : groupShape 0 = true ∧ groupShape 1 = true ∧ groupShape 2 = true := by decide +kernel

theorem sublist_flatten' {α : Type} {l1 l2 : List (List α)} (h : l1.Sublist l2) : l1.flatten.Sublist l2.flatten := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons a _ ih => exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => simpa using List.Sublist.append_left ih a

theorem prodL_of_forall₂ {α : Type} : ∀ (Ls : List (List α)) (l : List α), List.Forall₂ (· ∈ ·) l Ls → l ∈ prodL Ls
  | [], l, h => by cases h; simp [prodL]
  | L :: Ls, l, h => by
    cases h with
    | cons ha hr =>
      simp only [prodL, List.mem_flatMap, List.mem_map]
      exact ⟨_, ha, _, prodL_of_forall₂ Ls _ hr, rfl⟩

theorem cornerOf_len (t : Nat) (n : ℝ) (r : EL.Support.Row) : (cornerOf t n r).length = if t = 0 then 1 else 2 := by
  unfold cornerOf; split_ifs <;> rfl

theorem cornerOf_mem (t : Nat) (n : ℝ) (r : EL.Support.Row) : cornerOf t n r ∈ corners t := by
  unfold cornerOf corners; split_ifs <;> simp_all

theorem cornerOf_le (t : Nat) (n : ℝ) (r : EL.Support.Row) (c : Nat) (h : c ∈ cornerOf t n r) : c ≤ 1 := by
  unfold cornerOf at h; split_ifs at h <;> simp at h <;> omega

theorem cornerOf_val (t : Nat) (n : ℝ) (hn : n ≠ 0) (r : EL.Support.Row) (hr : r = (0, 0) ∨ r = (n, 0) ∨ r = (0, n)) :
    ((cornerOf t n r).getD 0 0 : ℝ) * n = r.1 ∧ (t ≠ 0 → ((cornerOf t n r).getD 1 0 : ℝ) * n = r.2) := by
  have h1 : ((0 : ℝ), (0 : ℝ)) ≠ (n, 0) := by intro h; simp [Prod.ext_iff] at h; exact hn h.symm
  have h2 : ((0 : ℝ), (0 : ℝ)) ≠ (0, n) := by intro h; simp [Prod.ext_iff] at h; exact hn h.symm
  have h3 : ((0 : ℝ), n) ≠ (n, 0) := by intro h; simp [Prod.ext_iff] at h; exact hn h.2
  rcases hr with rfl | rfl | rfl
  · unfold cornerOf; rw [if_neg h1, if_neg h2]
    refine ⟨by split_ifs <;> simp, fun ht => by rw [if_neg ht]; simp⟩
  · unfold cornerOf; rw [if_pos rfl]
    refine ⟨by split_ifs <;> simp, fun ht => by rw [if_neg ht]; simp⟩
  · unfold cornerOf; rw [if_neg h3, if_pos rfl]
    refine ⟨by split_ifs <;> simp, fun ht => by rw [if_neg ht]; simp⟩

theorem asgOf_fst (t : Nat) (n : ℝ) (B : Nat → EL.Support.Row) (us : List (List Nat))
    (hl : ∀ g ∈ us, g.length = if t = 0 then 1 else 2) : (asgOf t n B us).map Prod.fst = us.flatten := by
  unfold asgOf
  induction us with
  | nil => rfl
  | cons g us ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.map_append, List.flatten_cons]
    rw [ih (fun g' h => hl g' (List.mem_cons_of_mem _ h)), List.map_fst_zip]
    rw [cornerOf_len, hl g List.mem_cons_self]

theorem mem_zip_self_map {α β : Type} (l : List α) (f : α → β) (a : α) (h : a ∈ l) : (a, f a) ∈ l.zip (l.map f) := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr (ih h)

/-- **every vertex of the slots gives a letter in the generator cone** -/
theorem vertex_inCone (t : Nat) (ht : t < 3) (vl : List (Nat × Nat)) (hvl : vl ∈ monomials t) (n W : ℝ) (hn : 1 ≤ n)
    (hW : 2 * n - 1 ≤ W) (x : Nat → ℝ) (hx0 : x 0 = n) (hx1 : x 1 = W) (B : Nat → EL.Support.Row)
    (hB : ∀ s ≤ 4, B s = (0, 0) ∨ B s = (n, 0) ∨ B s = (0, n)) :
    InCone {G | ∃ g ∈ gensOf t, G = mat (letterOf t g) n W} (rMat t vl (place x B)) := by
  have hlen := (mon_facts t ht vl hvl).1
  set S := allowedVars t vl false with hS
  have hsem := symLetter_sem (place x B) S List.mem_cons_self t vl false (bounds_of_mon t ht vl hvl false)
  have hrM : rMat t vl (place x B) = fun a b => kEntry (place x B) (symLetter t vl) a.val b.val := by
    funext a b; exact ((hsem.1 a b b.2)).symm
  have h0S : 0 ∉ S := by
    intro h0; rcases allowed_var t vl hlen 0 h0 with h | ⟨i, j, -, h, -⟩ <;> omega
  by_cases hL : (symLetter t vl).isEmpty = true
  · rw [hrM, List.isEmpty_iff.1 hL]
    refine ⟨[], by simp, ?_⟩
    funext a b; simp [kEntry]
  set L := symLetter t vl with hLdef
  set us := usedGroups t vl L
  set asg := asgOf t n B us
  have hgs : groupShape t = true := by interval_cases t; exacts [group_shape.1, group_shape.2.1, group_shape.2.2]
  have hgs' := List.all_eq_true.1 hgs vl hvl
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hgs'
  have hus : us.Sublist (groups t vl) := List.filter_sublist
  have husl : ∀ g ∈ us, g.length = if t = 0 then 1 else 2 := fun g hg => hgs'.2 g (hus.subset hg)
  have hfst := asgOf_fst t n B us husl
  have hgv : ∀ v ∈ (groups t vl).flatten, ∃ i j, j < (if t = 0 then 1 else 2) ∧ v = 2 + 2 * i + j ∧ i ≤ 4 ∧
      (List.range (if t = 0 then 1 else 2)).map (yv i) ∈ groups t vl := by
    intro v hv
    have hvS : v ∈ S := List.mem_cons_of_mem _ (by simp only [Bool.false_eq_true, ite_false, List.append_nil]; exact hv)
    rcases allowed_var t vl hlen v hvS with h | h
    · exfalso
      obtain ⟨g, hg, hvg⟩ := List.mem_flatten.1 hv
      rcases (mem_groups t vl g).1 hg with ⟨q, -, -, rfl⟩ | ⟨-, rfl⟩ <;>
        (obtain ⟨j, -, hj⟩ := List.mem_map.1 hvg; simp only [yv, kv] at hj; omega)
    · exact h
  have hA : AsgOK asg := by
    refine ⟨?_, fun q hq => ?_⟩
    · rw [hfst]; exact (sublist_flatten' hus).nodup (of_decide_eq_true hgs'.1)
    · have h1 : q.1 ∈ us.flatten := by rw [← hfst]; exact List.mem_map_of_mem hq
      obtain ⟨i, j, hj, hv, hi, -⟩ := hgv q.1 ((sublist_flatten' hus).subset h1)
      have hj2 : j < 2 := by split_ifs at hj <;> omega
      refine ⟨by omega, by unfold NV; omega, ?_⟩
      obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.1 hq
      have hq2 := (List.of_mem_zip hqr).2
      obtain ⟨g', -, hg'⟩ := List.mem_map.1 (List.of_mem_zip hr).2
      rw [← hg'] at hq2
      exact cornerOf_le t n _ _ hq2
  -- every occurring variable is W or a variable of a used block
  have hocc : ∀ e ∈ L, ∀ tm ∈ e.2.2, ∀ v < NV, dig tm.2 v ≠ 0 →
      v = 1 ∨ ∃ i j, j < (if t = 0 then 1 else 2) ∧ v = 2 + 2 * i + j ∧ i ≤ 4 ∧
        (List.range (if t = 0 then 1 else 2)).map (yv i) ∈ us := by
    intro e he tm htm v hv hd
    have hvS : v ∈ S := by by_contra h; exact hd ((hsem.2 e he tm htm).2.2 v hv h)
    rcases allowed_var t vl hlen v hvS with h | ⟨i, j, hj, hvij, hi, hg⟩
    · exact Or.inl h
    · refine Or.inr ⟨i, j, hj, hvij, hi, List.mem_filter.2 ⟨hg, List.any_eq_true.2 ⟨v, ?_, ?_⟩⟩⟩
      · rw [hvij]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
      · exact List.any_eq_true.2 ⟨e, he, List.any_eq_true.2 ⟨tm, htm, decide_eq_true (Nat.pos_of_ne_zero hd)⟩⟩
  -- the assignment of a variable of a used block
  have hasg : ∀ i j, j < (if t = 0 then 1 else 2) → (List.range (if t = 0 then 1 else 2)).map (yv i) ∈ us →
      (2 + 2 * i + j, (cornerOf t n (B i)).getD j 0) ∈ asg := by
    intro i j hj hg
    have hslot : slotOf ((List.range (if t = 0 then 1 else 2)).map (yv i)) = i := by
      unfold slotOf yv; split_ifs <;> simp [List.range_succ]
    have hz := mem_zip_self_map us (fun g => cornerOf t n (B (slotOf g))) _ hg
    refine List.mem_flatMap.2 ⟨_, hz, ?_⟩
    simp only [hslot]
    rw [List.mem_iff_getElem]
    refine ⟨j, by simp [cornerOf_len]; split_ifs at hj ⊢ <;> omega, ?_⟩
    simp [yv, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by rw [cornerOf_len]; exact hj)]; simp
  have hcov : ∀ e ∈ L, ∀ tm ∈ e.2.2, ∀ v < NV, 2 ≤ v → dig tm.2 v ≠ 0 → ∃ c, (v, c) ∈ asg := by
    intro e he tm htm v hv h2 hd
    rcases hocc e he tm htm v hv hd with h | ⟨i, j, hj, rfl, -, hg⟩
    · omega
    · exact ⟨_, hasg i j hj hg⟩
  have hlook0 : ∀ v, v < 2 → asg.lookup v = none := by
    intro v hv; apply lookup_none; intro q hq
    exact fun e => by have := (hA.2 q hq).1; omega
  -- the vertex letter
  have hV : vertexLetter asg L ∈ vertexLetters t vl := by
    unfold vertexLetters
    rw [← hLdef, if_neg hL]
    refine List.mem_map.2 ⟨us.map (fun g => cornerOf t n (B (slotOf g))), prodL_of_forall₂ _ _ ?_, rfl⟩
    have : ∀ (l : List (List Nat)), List.Forall₂ (· ∈ ·) (l.map (fun g => cornerOf t n (B (slotOf g))))
        (l.map (fun _ => corners t)) := by
      intro l; induction l with
      | nil => exact List.Forall₂.nil
      | cons g l ih => exact List.Forall₂.cons (cornerOf_mem t n _) ih
    exact this us
  have hcone := gen_inCone t ht vl hvl _ hV n W hn hW
  have heq : genMat (vertexLetter asg L) n W = rMat t vl (place x B) := by
    funext a b
    rw [hrM]
    show Poly.eval (xs n W) (gEntry (vertexLetter asg L) a.val b.val) = _
    rw [vertexLetter_eval n W asg hA S h0S L hsem.2 hcov]
    apply kEntry_congr; intro e he tm htm v hv hd
    rcases hocc e he tm htm v hv hd with rfl | ⟨i, j, hj, rfl, hi, hg⟩
    · simp only [substVal, hlook0 1 (by norm_num), xs, place_low x B 1 (by norm_num), hx1]; norm_num
    · have hn0 : n ≠ 0 := by linarith
      simp only [substVal, lookup_of_mem asg hA.1 _ (hasg i j hj hg)]
      have hj2 : j < 2 := by split_ifs at hj <;> omega
      have hxs : xs n W 0 = n := by simp [xs]
      rw [hxs]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [Nat.add_zero, place_a x B i hi]; exact (cornerOf_val t n hn0 (B i) (hB i hi)).1
      · rw [show 2 + 2 * i + 1 = 3 + 2 * i by omega, place_b x B i hi]
        have ht0 : t ≠ 0 := by intro h; rw [if_pos h] at hj; omega
        exact (cornerOf_val t n hn0 (B i) (hB i hi)).2 ht0
  rw [← heq]; exact hcone

/-! ### Lemma S55 for the local letters -/

theorem inCone_add_smul (S : Set Mat) (c : ℝ) (hc : 0 ≤ c) (A B : Mat) (hA : InCone S A) (hB : InCone S B) :
    InCone S (c • A + B) := by
  obtain ⟨la, ha, rfl⟩ := hA
  obtain ⟨lb, hb, rfl⟩ := hB
  refine ⟨la.map (fun q => (c * q.1, q.2)) ++ lb, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.1 hq with h | h
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 h
      exact ⟨mul_nonneg hc (ha q' hq').1, (ha q' hq').2⟩
    · exact hb q h
  · rw [List.map_append, List.sum_append, List.map_map]
    congr 1
    induction la with
    | nil => simp
    | cons q la ih =>
      simp only [List.map_cons, List.sum_cons, smul_add, Function.comp_apply, smul_smul]
      rw [ih (fun q' h => ha q' (List.mem_cons_of_mem _ h))]

theorem inCone_sum (S : Set Mat) (w : List (ℝ × Mat)) (h : ∀ q ∈ w, 0 ≤ q.1 ∧ InCone S q.2) :
    InCone S (w.map (fun q => q.1 • q.2)).sum := by
  induction w with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons q w ih =>
    rw [List.map_cons, List.sum_cons]
    exact inCone_add_smul S q.1 (h q List.mem_cons_self).1 _ _ (h q List.mem_cons_self).2
      (ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')))

theorem convex_tri (n : ℝ) (hn : 0 < n) (r : EL.Support.Row) (hr : EL.Hull.tri n r) :
    EL.Hull.IsConvexComb [(0, 0), (n, 0), (0, n)] r := by
  obtain ⟨a, b⟩ := r
  obtain ⟨ha, hb, hab⟩ := hr
  refine ⟨[(1 - a / n - b / n, (0, 0)), (a / n, (n, 0)), (b / n, (0, n))], ?_, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨?_, by simp⟩
      have : a / n + b / n ≤ 1 := by rw [← add_div, div_le_one hn]; exact hab
      simp only; linarith
    · exact ⟨div_nonneg ha hn.le, by simp⟩
    · exact ⟨div_nonneg hb hn.le, by simp⟩
  · first | simp | (simp; ring)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.smul_mk, smul_eq_mul, mul_zero,
      Prod.mk_add_mk, add_zero, zero_add]
    ext <;> simp <;> field_simp

theorem place_self (x : Nat → ℝ) : place x (fun s => (x (2 + 2 * s), x (3 + 2 * s))) = x := by
  funext v; unfold place
  split_ifs with h1 h2
  · show x (2 + 2 * ((v - 2) / 2)) = x v; congr 1; omega
  · show x (3 + 2 * ((v - 2) / 2)) = x v; congr 1; omega
  · rfl

/-- **Lemma S55 for the local letters (S55-LOCAL)**: for every local monomial, if every position block
(y_{s,0}, y_{s,1}) for s ≤ 3 and (κ₀, κ₁) lies in n·Δ₁ (n ≥ 1, W ≥ 2n − 1), the real letter (the template computation
at these positions) lies in the cone of the generators of its tier type -/
theorem S55_local (t : Nat) (ht : t < 3) (vl : List (Nat × Nat)) (hvl : vl ∈ monomials t) (n W : ℝ) (hn : 1 ≤ n)
    (hW : 2 * n - 1 ≤ W) (x : Nat → ℝ) (hx0 : x 0 = n) (hx1 : x 1 = W)
    (hpos : ∀ s ≤ 4, EL.Hull.tri n (x (2 + 2 * s), x (3 + 2 * s))) :
    InCone {G | ∃ g ∈ gensOf t, G = mat (letterOf t g) n W} (rMat t vl x) := by
  set B : Nat → EL.Support.Row := fun s => (x (2 + 2 * s), x (3 + 2 * s))
  have hf := rMat_blockAffine t ht vl hvl x
  obtain ⟨w, hw, -, hfx⟩ := EL.Hull.multiaffine_vertex (fun B => rMat t vl (place x B)) hf
    (fun _ => [(0, 0), (n, 0), (0, n)]) B 5 (fun j hj => convex_tri n (by linarith) _ (hpos j (by omega)))
  have : rMat t vl x = rMat t vl (place x B) := by rw [place_self]
  rw [this, hfx]
  apply inCone_sum
  intro q hq
  obtain ⟨h0, B', ⟨hB'1, -⟩, hq2⟩ := hw q hq
  refine ⟨h0, ?_⟩
  rw [hq2]
  apply vertex_inCone t ht vl hvl n W hn hW x hx0 hx1 B'
  intro s hs
  have := hB'1 s (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  exact this

/-! ### translation (first and middle tiers) and words -/

/-- translate every slot (y_{s,·} and κ) by the same vector c -/
def shift (x : Nat → ℝ) (c : EL.Support.Row) (v : Nat) : ℝ :=
  if 2 ≤ v ∧ v < 12 then x v + (if v % 2 = 0 then c.1 else c.2) else x v

theorem shift_slot (x : Nat → ℝ) (c : EL.Support.Row) (s r : Nat) (hs : s ≤ 4) (hr : r < 2) :
    shift x c (2 + 2 * s + r) = x (2 + 2 * s + r) + (if r = 0 then c.1 else c.2) := by
  unfold shift; rw [if_pos ⟨by omega, by omega⟩]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · rw [if_pos (by omega), if_pos rfl]
  · rw [if_neg (by omega), if_neg (by omega)]

theorem kEval_dd_shift (x : Nat → ℝ) (c : EL.Support.Row) (typ i r : Nat) (h2 : typ ≠ 2) (hi : i ≤ 4) (hr : r < 2) :
    kEval (shift x c) (dd typ i r) = kEval x (dd typ i r) := by
  unfold dd; rw [if_neg h2]
  have h1 : yv i r < NV := by unfold yv NV; omega
  have h3 : kv r < NV := by unfold kv NV; omega
  rw [kEval_padd, kEval_padd, kEval_kneg, kEval_kneg, kEval_vP _ _ h1, kEval_vP _ _ h1, kEval_vP _ _ h3, kEval_vP _ _ h3]
  have e1 := shift_slot x c i r hi hr
  have e2 := shift_slot x c 4 r le_rfl hr
  unfold yv kv
  rw [e1, show 10 + r = 2 + 2 * 4 + r by omega, e2]; ring

theorem rows_shift (x : Nat → ℝ) (c : EL.Support.Row) (typ k i : Nat) (h2 : typ < 2) (hi : i ≤ 4) :
    ∀ col ∈ cols typ k i, realRow (shift x c) col.row = realRow x col.row := by
  have hform : realRow (shift x c) (formRow typ i) = realRow x (formRow typ i) := by
    unfold formRow realRow
    rcases typ with _ | _ | typ
    · simp only [List.map_cons, List.map_nil, kEval_kneg, kEval_dd_shift x c 0 i 0 (by omega) hi (by omega), kEval_one]
    · simp only [List.map_cons, List.map_nil, kEval_kneg, kEval_padd, kEval_one,
        kEval_dd_shift x c 1 i 0 (by omega) hi (by omega), kEval_dd_shift x c 1 i 1 (by omega) hi (by omega)]
    · omega
  have hone : ∀ r, realRow (shift x c) [(r, one)] = realRow x [(r, one)] := by
    intro r; simp [realRow, kEval_one]
  intro col hcol
  unfold cols at hcol
  split_ifs at hcol <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hcol
  · subst hcol; exact hone 2
  · subst hcol; exact hone 3
  · subst hcol; exact hone 1
  · subst hcol; exact hform
  · rcases hcol with rfl | rfl
    · show realRow _ (formRow typ i ++ _) = realRow _ (formRow typ i ++ _)
      unfold realRow at hform hone ⊢; rw [List.map_append, List.map_append, hform, hone]
    · exact hone _

theorem rRowsFold_congr (y y' : Nat → ℝ) (ch : List Col) (h : ∀ c ∈ ch, realRow y c.row = realRow y' c.row) :
    rRowsFold y ch = rRowsFold y' ch := by
  unfold rRowsFold
  generalize runitR = acc
  induction ch generalizing acc with
  | nil => rfl
  | cons c ch ih =>
    simp only [List.foldl_cons]
    rw [h c List.mem_cons_self]; exact ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) _

/-- **the first and middle letters depend on y − κ only** (TRANSLATION-SEMANTIC-LINK, first and middle tiers) -/
theorem rLetter_shift (t : Nat) (ht : t < 2) (vl : List (Nat × Nat)) (hvl : vl ∈ monomials t) (x : Nat → ℝ)
    (c : EL.Support.Row) (s so : Nat) : rLetter t vl false (shift x c) s so = rLetter t vl false x s so := by
  have hm := mon_facts t (by omega) vl hvl
  unfold rLetter
  split_ifs
  · congr 1; apply List.flatMap_congr; intro ch hch
    obtain ⟨-, hc⟩ := choices_struct t vl false ch hch (fun q h => ⟨(hm.2.2 q h).1, (hm.2.2 q h).2.1⟩)
    rw [rRowsFold_congr (shift x c) x ch (fun col hcol => by
      obtain ⟨q, hq, hcq⟩ := hc col hcol
      have := List.snd_lt_of_mem_zipIdx hq
      exact rows_shift x c t q.1.1 q.2 ht (by omega) col hcq)]
    have : shift x c 1 = x 1 := by unfold shift; rw [if_neg (by omega)]
    rw [this]
  · rfl

theorem shift_low (x : Nat → ℝ) (c : EL.Support.Row) (v : Nat) (hv : v < 2) : shift x c v = x v := by
  unfold shift; rw [if_neg (by omega)]

/-- **S55 with the common translation (first and middle tiers)**: if the translated position blocks lie in n·Δ₁, the
letter at the original positions is in the generator cone -/
theorem S55_translate (t : Nat) (ht : t < 2) (vl : List (Nat × Nat)) (hvl : vl ∈ monomials t) (n W : ℝ) (hn : 1 ≤ n)
    (hW : 2 * n - 1 ≤ W) (x : Nat → ℝ) (hx0 : x 0 = n) (hx1 : x 1 = W) (c : EL.Support.Row)
    (hpos : ∀ s ≤ 4, EL.Hull.tri n (x (2 + 2 * s) + c.1, x (3 + 2 * s) + c.2)) :
    InCone {G | ∃ g ∈ gensOf t, G = mat (letterOf t g) n W} (rMat t vl x) := by
  have heq : rMat t vl x = rMat t vl (shift x c) := by
    funext a b; simp only [rMat]; rw [rLetter_shift t ht vl hvl x c]
  rw [heq]
  refine S55_local t (by omega) vl hvl n W hn hW (shift x c) (by rw [shift_low _ _ 0 (by norm_num), hx0])
    (by rw [shift_low _ _ 1 (by norm_num), hx1]) (fun s hs => ?_)
  have e1 := shift_slot x c s 0 hs (by norm_num)
  have e2 := shift_slot x c s 1 hs (by norm_num)
  simp only [Nat.add_zero, if_pos, ite_true, one_ne_zero, ite_false] at e1 e2
  rw [e1, show 2 + 2 * s + 1 = 3 + 2 * s by omega] at *
  rw [e2]; exact hpos s hs

/-- **words**: products of letters at admissible positions are in the word cone of their tier types -/
theorem S55_word (W : ℝ) (items : List (Nat × List (Nat × Nat) × ℝ × (Nat → ℝ)))
    (h : ∀ q ∈ items, q.1 < 3 ∧ q.2.1 ∈ monomials q.1 ∧ 1 ≤ q.2.2.1 ∧ 2 * q.2.2.1 - 1 ≤ W ∧ q.2.2.2 0 = q.2.2.1 ∧
      q.2.2.2 1 = W ∧ ∀ s ≤ 4, EL.Hull.tri q.2.2.1 (q.2.2.2 (2 + 2 * s), q.2.2.2 (3 + 2 * s))) :
    InCone (wordSetL (items.map (fun q => {G | ∃ g ∈ gensOf q.1, G = mat (letterOf q.1 g) q.2.2.1 W})))
      (items.map (fun q => rMat q.1 q.2.1 q.2.2.2)).prod := by
  have := word_inConeL (items.map (fun q => ({G | ∃ g ∈ gensOf q.1, G = mat (letterOf q.1 g) q.2.2.1 W},
    rMat q.1 q.2.1 q.2.2.2))) (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h q hq
      exact S55_local q.1 h1 q.2.1 h2 q.2.2.1 W h3 h4 q.2.2.2 h5 h6 h7)
  simpa [List.map_map, Function.comp_def] using this

/-! ### translation of the last tier -/

noncomputable def proj (y : Nat → ℝ) (c : Col) : List (Nat × Int) × List (Nat × ℝ) × Nat := (c.law, realRow y c.row, c.fac)

theorem prodL_map {α β : Type} (f : α → β) : ∀ Ls : List (List α), prodL (Ls.map (List.map f)) = (prodL Ls).map (List.map f)
  | [] => rfl
  | L :: Ls => by
    simp only [List.map_cons, prodL, prodL_map f Ls, List.flatMap_map, List.map_flatMap, List.map_map]
    rfl

theorem choices_proj (typ : Nat) (vl : List (Nat × Nat)) (sh sh' : Bool) (y y' : Nat → ℝ)
    (hc : ∀ q ∈ vl.zipIdx, (cols typ q.1.1 q.2 sh).map (proj y) = (cols typ q.1.1 q.2 sh').map (proj y')) :
    (choices typ vl sh).map (List.map (proj y)) = (choices typ vl sh').map (List.map (proj y')) := by
  unfold choices
  rw [List.map_map, List.map_map]
  have key : ∀ (sh0 : Bool) (y0 : Nat → ℝ), (List.map (proj y0) ∘ List.flatten) =
      (List.flatten ∘ List.map (List.map (proj y0))) := by
    intro sh0 y0; funext l; simp [List.map_flatten]
  rw [key sh y, key sh' y', ← List.map_map, ← List.map_map, ← prodL_map, ← prodL_map]
  congr 2
  rw [List.map_map, List.map_map]
  apply List.map_congr_left; intro q hq
  simp only [Function.comp_apply]
  split_ifs
  · simp only [List.map_cons, List.map_nil, hc q hq]
  · rw [List.map_map, List.map_map]
    have := hc q hq
    calc (cols typ q.1.1 q.2 sh).map (List.map (proj y) ∘ fun c => [c])
        = ((cols typ q.1.1 q.2 sh).map (proj y)).map (fun p => [p]) := by rw [List.map_map]; rfl
      _ = ((cols typ q.1.1 q.2 sh').map (proj y')).map (fun p => [p]) := by rw [this]
      _ = _ := by rw [List.map_map]; rfl

theorem lawFold_proj (y : Nat → ℝ) (ch : List Col) : lawFold ch = ((ch.map (proj y)).foldl (fun acc p => wedgeLaw acc p.1) unitL) := by
  unfold lawFold; rw [List.foldl_map]; rfl
theorem rRowsFold_proj (y : Nat → ℝ) (ch : List Col) :
    rRowsFold y ch = ((ch.map (proj y)).foldl (fun acc p => rwedgeRow acc p.2.1) runitR) := by
  unfold rRowsFold; rw [List.foldl_map]; rfl
theorem facSum_proj (y : Nat → ℝ) (ch : List Col) : facSum ch = ((ch.map (proj y)).foldr (fun p a => p.2.2 + a) 0) := by
  unfold facSum; rw [List.foldr_map]; rfl

theorem rLetter_proj (typ : Nat) (vl : List (Nat × Nat)) (sh : Bool) (y : Nat → ℝ) (s so : Nat) :
    rLetter typ vl sh y s so = if s ∈ insOf typ then rsum so (((choices typ vl sh).map (List.map (proj y))).flatMap
      (fun pch => rcontrib typ s (pch.foldl (fun acc p => wedgeLaw acc p.1) unitL)
        (pch.foldl (fun acc p => rwedgeRow acc p.2.1) runitR) (y 1 ^ pch.foldr (fun p a => p.2.2 + a) 0))) else 0 := by
  unfold rLetter
  split_ifs
  · rw [List.flatMap_map]; congr 1; apply List.flatMap_congr; intro ch _
    rw [lawFold_proj y, rRowsFold_proj y, facSum_proj y]
  · rfl

/-- translate the position blocks y_{s,·}, s ≤ 3, by c (κ unchanged) -/
def shiftY (x : Nat → ℝ) (c : EL.Support.Row) (v : Nat) : ℝ :=
  if 2 ≤ v ∧ v < 10 then x v + (if v % 2 = 0 then c.1 else c.2) else x v

theorem cols_last_proj (z : Nat → ℝ) (k i : Nat) (hi : i ≤ 3) :
    (cols 2 k i true).map (proj z) = (cols 2 k i false).map (proj (shiftY z (z 12, z 13))) := by
  have hdd : ∀ r < 2, kEval z (dd 2 i r true) = kEval (shiftY z (z 12, z 13)) (dd 2 i r false) := by
    intro r hr
    have h1 : yv i r < NV := by unfold yv NV; omega
    have h2 : 12 + r < NV := by unfold NV; omega
    unfold dd; simp only [if_true, ite_true, Bool.false_eq_true, ite_false]
    rw [kEval_padd, kEval_vP _ _ h1, kEval_vP _ _ h2, kEval_vP _ _ h1]
    unfold shiftY yv; rw [if_pos ⟨by omega, by omega⟩]
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega)]
  have hform : realRow z (formRow 2 i true) = realRow (shiftY z (z 12, z 13)) (formRow 2 i false) := by
    unfold formRow realRow
    simp only [List.map_cons, List.map_nil, kEval_kneg, kEval_padd, kEval_one, hdd 0 (by norm_num), hdd 1 (by norm_num)]
    unfold kEval; simp [keyEval_zero]
  have hone : ∀ r, realRow z [(r, one)] = realRow (shiftY z (z 12, z 13)) [(r, one)] := by
    intro r; simp [realRow, kEval_one]
  have happ : realRow z (formRow 2 i true ++ [(route 2 k, one)]) =
      realRow (shiftY z (z 12, z 13)) (formRow 2 i false ++ [(route 2 k, one)]) := by
    unfold realRow at hform hone ⊢; rw [List.map_append, List.map_append, hform, hone]
  unfold cols proj
  split_ifs
  all_goals simp only [List.map_cons, List.map_nil]
  · rw [hone 2]
  · rw [hone 3]
  · rw [hone 1]
  · rw [hform]
  · rw [happ, hone]

/-- **the last letter is invariant under the translation of all positions** (TRANSLATION-SEMANTIC-LINK, last tier):
uses `last_translation` (symbolic, 100 monomials) through the evaluation `symLetter_sem` -/
theorem rLetter_last_shift (vl : List (Nat × Nat)) (hvl : vl ∈ monomials 2) (x : Nat → ℝ) (c : EL.Support.Row)
    (s so : Nat) (hso : so < 20) : rLetter 2 vl false (shiftY x c) s so = rLetter 2 vl false x s so := by
  have hlen := (mon_facts 2 (by norm_num) vl hvl).1
  set z : Nat → ℝ := fun v => if v = 12 then c.1 else if v = 13 then c.2 else x v with hz
  have semF := fun y => symLetter_sem y _ List.mem_cons_self 2 vl false (bounds_of_mon 2 (by norm_num) vl hvl false)
  have semT := symLetter_sem z _ List.mem_cons_self 2 vl true (bounds_of_mon 2 (by norm_num) vl hvl true)
  -- occurring variables of the untranslated last letter are below 12
  have hlow : ∀ (y y' : Nat → ℝ), (∀ v < 12, y v = y' v) → rLetter 2 vl false y s so = rLetter 2 vl false y' s so := by
    intro y y' hyy
    rw [← (semF y).1 s so hso, ← (semF y').1 s so hso]
    apply kEntry_congr; intro e he tm htm v hv hd
    have hvS : v ∈ allowedVars 2 vl false := by by_contra h; exact hd (((semF y).2 e he tm htm).2.2 v hv h)
    rcases allowed_var 2 vl hlen v hvS with h | ⟨i, j, hj, hvij, hi, -⟩
    · exact hyy v (by omega)
    · have : j < 2 := by simpa using hj
      exact hyy v (by omega)
  have hlt : (symLetter 2 vl true) = symLetter 2 vl := by
    have := List.all_eq_true.1 last_translation vl hvl
    unfold transOK at this; exact beq_iff_eq.1 this
  have hc : ∀ q ∈ vl.zipIdx, (cols 2 q.1.1 q.2 true).map (proj z) =
      (cols 2 q.1.1 q.2 false).map (proj (shiftY z (z 12, z 13))) := by
    intro q hq; have := List.snd_lt_of_mem_zipIdx hq
    exact cols_last_proj z q.1.1 q.2 (by omega)
  have hproj : rLetter 2 vl true z s so = rLetter 2 vl false (shiftY z (z 12, z 13)) s so := by
    rw [rLetter_proj, rLetter_proj, choices_proj 2 vl true false z _ hc]
    have : shiftY z (z 12, z 13) 1 = z 1 := by unfold shiftY; rw [if_neg (by omega)]
    rw [this]
  calc rLetter 2 vl false (shiftY x c) s so
      = rLetter 2 vl false (shiftY z (z 12, z 13)) s so := by
        apply hlow; intro v hv
        unfold shiftY; simp only [hz]
        split_ifs <;> first | rfl | omega | simp_all
    _ = rLetter 2 vl true z s so := hproj.symm
    _ = kEntry z (symLetter 2 vl true) s so := (semT.1 s so hso).symm
    _ = kEntry z (symLetter 2 vl false) s so := by rw [hlt]
    _ = rLetter 2 vl false z s so := (semF z).1 s so hso
    _ = rLetter 2 vl false x s so := by
        apply hlow; intro v hv; simp only [hz]; rw [if_neg (by omega), if_neg (by omega)]

/-- **S55 with the translation on the last tier**: the position blocks y₀..y₃ are translated by c (κ is not, as in the
last-tier template); if the translated blocks and κ lie in n·Δ₁, the last-tier letter lies in the cone of its generators. -/
theorem S55_translate_last (vl : List (Nat × Nat)) (hvl : vl ∈ monomials 2) (n W : ℝ) (hn : 1 ≤ n)
    (hW : 2 * n - 1 ≤ W) (x : Nat → ℝ) (hx0 : x 0 = n) (hx1 : x 1 = W) (c : EL.Support.Row)
    (hpos : ∀ s ≤ 3, EL.Hull.tri n (x (2 + 2 * s) + c.1, x (3 + 2 * s) + c.2))
    (hk : EL.Hull.tri n (x 10, x 11)) :
    InCone {G | ∃ g ∈ gensOf 2, G = mat (letterOf 2 g) n W} (rMat 2 vl x) := by
  have heq : rMat 2 vl x = rMat 2 vl (shiftY x c) := by
    funext a b; simp only [rMat]; exact (rLetter_last_shift vl hvl x c a.val b.val b.isLt).symm
  rw [heq]
  refine S55_local 2 (by norm_num) vl hvl n W hn hW (shiftY x c) ?_ ?_ (fun s hs => ?_)
  · unfold shiftY; rw [if_neg (by omega), hx0]
  · unfold shiftY; rw [if_neg (by omega), hx1]
  rcases (show s ≤ 3 ∨ s = 4 by omega) with h | rfl
  · have e1 : shiftY x c (2 + 2 * s) = x (2 + 2 * s) + c.1 := by
      unfold shiftY; rw [if_pos ⟨by omega, by omega⟩, if_pos (by omega)]
    have e2 : shiftY x c (3 + 2 * s) = x (3 + 2 * s) + c.2 := by
      unfold shiftY; rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega)]
    rw [e1, e2]; exact hpos s h
  · have e1 : shiftY x c (2 + 2 * 4) = x 10 := by unfold shiftY; rw [if_neg (by omega)]
    have e2 : shiftY x c (3 + 2 * 4) = x 11 := by unfold shiftY; rw [if_neg (by omega)]
    rw [e1, e2]; exact hk

end EL.LGen
