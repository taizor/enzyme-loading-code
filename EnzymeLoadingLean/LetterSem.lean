/-
  Phase 08 (A1, A3): the real letter and the evaluation of the symbolic letter.

  The *real letter* `rLetter typ vl sh x s so` is the same computation as `symLetter` over ℝ: the rows of the columns are
  the templates evaluated at the point x (variable 0 = n, 1 = W, 2 + 2i + j = y_{i,j}, 10 + j = κ_j, 12 + j = t_j), the
  wedge is the real wedge `rwedgeRow` (same signs), the factor of the carrier columns is W^c.  `symLetter_sem`: under the
  key invariant (`Good`, total degree ≤ 8 < 16) the evaluation of every entry of the symbolic letter equals the real
  letter; the intermediate products never carry (each operation is checked by the lemmas of KPolySem).
  The invariant holds for all local monomials (`rows_good`, `choice_bounds`).
-/
import EnzymeLoadingLean.KPolySem

namespace EL.LGen
open EL EL.S88

/-! ### the real wedge -/

noncomputable def realRow (x : Nat → ℝ) (r : List (Nat × KPoly)) : List (Nat × ℝ) := r.map (fun t => (t.1, kEval x t.2))

noncomputable def rwedgeRow (cur : List ℝ) (v : List (Nat × ℝ)) : List ℝ :=
  (List.range 16).map (fun m => v.foldr (fun t acc =>
    if m.testBit t.1 then (sgn (m - 2 ^ t.1) t.1 : ℝ) * cur.getD (m - 2 ^ t.1) 0 * t.2 + acc else acc) 0)

noncomputable def runitR : List ℝ := (List.range 16).map (fun m => if m = 0 then 1 else 0)

theorem getD_kEval (x : Nat → ℝ) (cur : List KPoly) (i : Nat) :
    (cur.map (kEval x)).getD i 0 = kEval x (cur.getD i []) := by
  rw [show (0 : ℝ) = kEval x [] from rfl, List.getD_map]

theorem PG_getD (S : List Nat) (a : Nat) (cur : List KPoly) (h : ∀ p ∈ cur, PG S a p) (i : Nat) :
    PG S a (cur.getD i []) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : cur[i]? with _ | p
  · intro u hu; simp at hu
  · exact h p (List.mem_of_getElem? hi)

theorem wedgeRow_sem (x : Nat → ℝ) (S : List Nat) (a : Nat) (cur : List KPoly) (v : List (Nat × KPoly))
    (hc : ∀ p ∈ cur, PG S a p) (hv : ∀ t ∈ v, PG S 1 t.2) (ha : a + 1 ≤ 15) :
    (wedgeRow cur v).map (kEval x) = rwedgeRow (cur.map (kEval x)) (realRow x v) ∧
      ∀ p ∈ wedgeRow cur v, PG S (a + 1) p := by
  have hm : ∀ m, kEval x (v.foldr (fun t acc => if m.testBit t.1 then
        padd (kmul (scal (sgn (m - 2 ^ t.1) t.1) (cur.getD (m - 2 ^ t.1) [])) t.2) acc else acc) []) =
      (realRow x v).foldr (fun t acc => if m.testBit t.1 then
        (sgn (m - 2 ^ t.1) t.1 : ℝ) * (cur.map (kEval x)).getD (m - 2 ^ t.1) 0 * t.2 + acc else acc) 0 ∧
      PG S (a + 1) (v.foldr (fun t acc => if m.testBit t.1 then
        padd (kmul (scal (sgn (m - 2 ^ t.1) t.1) (cur.getD (m - 2 ^ t.1) [])) t.2) acc else acc) []) := by
    intro m
    induction v with
    | nil => exact ⟨rfl, fun u hu => by simp at hu⟩
    | cons t v ih =>
      obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hv t' (List.mem_cons_of_mem _ ht'))
      simp only [List.foldr, realRow, List.map_cons] at ih1 ih2 ⊢
      have hs := PG_scal S a (sgn (m - 2 ^ t.1) t.1) _ (PG_getD S a cur hc (m - 2 ^ t.1))
      have ht := hv t List.mem_cons_self
      split_ifs
      · refine ⟨?_, PG_kmerge S (a + 1) _ _ (PG_kmul S a 1 _ _ hs ht ha).1 ih2⟩
        rw [kEval_padd, kEval_kmul_of x S a 1 _ _ hs ht ha, kEval_scal, ih1, getD_kEval]
      · exact ⟨ih1, ih2⟩
  refine ⟨?_, ?_⟩
  · unfold wedgeRow rwedgeRow; rw [List.map_map]; apply List.map_congr_left; intro m _; exact (hm m).1
  · intro p hp; unfold wedgeRow at hp; obtain ⟨m, -, rfl⟩ := List.mem_map.1 hp; exact (hm m).2

theorem unitR_sem (x : Nat → ℝ) : unitR.map (kEval x) = runitR := by
  unfold unitR runitR; rw [List.map_map]; apply List.map_congr_left; intro m _
  simp only [Function.comp_apply]; split_ifs
  · exact kEval_one x
  · rfl

theorem unitR_PG (S : List Nat) : ∀ p ∈ unitR, PG S 0 p := by
  intro p hp; unfold unitR at hp; obtain ⟨m, -, rfl⟩ := List.mem_map.1 hp
  split_ifs
  · exact PG_one S 0
  · intro u hu; simp at hu

/-- the real rows of a column choice -/
noncomputable def rRowsFold (x : Nat → ℝ) (ch : List Col) : List ℝ :=
  ch.foldl (fun acc c => rwedgeRow acc (realRow x c.row)) runitR

theorem fold_sem (x : Nat → ℝ) (S : List Nat) :
    ∀ (ch : List Col) (acc : List KPoly) (a : Nat), (∀ p ∈ acc, PG S a p) → (∀ c ∈ ch, ∀ t ∈ c.row, PG S 1 t.2) →
      a + ch.length ≤ 15 →
      (ch.foldl (fun acc c => wedgeRow acc c.row) acc).map (kEval x) =
        ch.foldl (fun acc c => rwedgeRow acc (realRow x c.row)) (acc.map (kEval x)) ∧
      ∀ p ∈ ch.foldl (fun acc c => wedgeRow acc c.row) acc, PG S (a + ch.length) p
  | [], acc, a, hacc, _, _ => ⟨rfl, by simpa using hacc⟩
  | c :: ch, acc, a, hacc, hrows, hlen => by
    have hw := wedgeRow_sem x S a acc c.row hacc (hrows c List.mem_cons_self) (by simp at hlen; omega)
    have ih := fold_sem x S ch (wedgeRow acc c.row) (a + 1) hw.2 (fun c' hc' => hrows c' (List.mem_cons_of_mem _ hc'))
      (by simp at hlen; omega)
    simp only [List.foldl_cons, List.length_cons]
    rw [← hw.1]
    exact ⟨ih.1, by have := ih.2; rwa [show a + 1 + ch.length = a + (ch.length + 1) by omega] at this⟩

/-! ### contributions and collection -/

/-- the real contributions (no test for empty polynomials: a zero value contributes 0) -/
noncomputable def rcontrib (typ s : Nat) (wl : List Int) (wr : List ℝ) (fac : ℝ) : List (Nat × ℝ) :=
  let I := if typ = 0 then (0, 0) else inMasks s
  (List.range 16).flatMap (fun Jl =>
    let a := wl.getD Jl 0
    if a = 0 || Jl &&& I.1 != 0 then [] else
    (List.range 16).filterMap (fun Jr =>
      let p := wr.getD Jr 0
      if Jr &&& I.2 != 0 then none else
      let Ml := I.1 ||| Jl
      let Mr := I.2 ||| Jr
      if (bitsOf Ml).length != (bitsOf Mr).length then none else
      let ok := if typ = 0 then !Ml.testBit 0 && !Mr.testBit 0 else Ml.testBit 0 && Mr.testBit 0
      if !ok then none else
      let ml := if typ = 0 then Ml else Ml - 1
      let mr := if typ = 0 then Mr else Mr - 1
      match outState ml mr with
      | none => none
      | some so =>
        if typ = 2 && so != 19 then none
        else some (so, ((msgn I.1 Jl * msgn I.2 Jr * a : Int) : ℝ) * p * fac)))

/-- the sum of the contributions to the outgoing state so -/
noncomputable def ksum (x : Nat → ℝ) (so : Nat) (cs : List (Nat × KPoly)) : ℝ :=
  ((cs.filter (fun c => c.1 == so)).map (fun c => kEval x c.2)).sum
noncomputable def rsum (so : Nat) (cs : List (Nat × ℝ)) : ℝ :=
  ((cs.filter (fun c => c.1 == so)).map (fun c => c.2)).sum

theorem ksum_append (x : Nat → ℝ) (so : Nat) (a b : List (Nat × KPoly)) : ksum x so (a ++ b) = ksum x so a + ksum x so b := by
  simp [ksum, List.filter_append]
theorem rsum_append (so : Nat) (a b : List (Nat × ℝ)) : rsum so (a ++ b) = rsum so a + rsum so b := by
  simp [rsum, List.filter_append]

theorem ksum_flatMap {α : Type} (x : Nat → ℝ) (so : Nat) (l : List α) (f : α → List (Nat × KPoly)) :
    ksum x so (l.flatMap f) = (l.map (fun a => ksum x so (f a))).sum := by
  induction l with
  | nil => simp [ksum]
  | cons a l ih => simp only [List.flatMap_cons, ksum_append, ih, List.map_cons, List.sum_cons]
theorem rsum_flatMap {α : Type} (so : Nat) (l : List α) (f : α → List (Nat × ℝ)) :
    rsum so (l.flatMap f) = (l.map (fun a => rsum so (f a))).sum := by
  induction l with
  | nil => simp [rsum]
  | cons a l ih => simp only [List.flatMap_cons, rsum_append, ih, List.map_cons, List.sum_cons]

/-- elementwise agreement of two filterMaps: a dropped symbolic term has value 0 -/
theorem sum_filterMap {α : Type} (x : Nat → ℝ) (so : Nat) (l : List α) (f : α → Option (Nat × KPoly))
    (g : α → Option (Nat × ℝ))
    (h : ∀ a ∈ l, (f a = none ∧ (g a = none ∨ ∃ o, g a = some (o, 0))) ∨
      ∃ o p, f a = some (o, p) ∧ g a = some (o, kEval x p)) :
    ksum x so (l.filterMap f) = rsum so (l.filterMap g) := by
  induction l with
  | nil => simp [ksum, rsum]
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.filterMap_cons, List.filterMap_cons]
    rcases h a List.mem_cons_self with ⟨hf, hg | ⟨o, hg⟩⟩ | ⟨o, p, hf, hg⟩
    · rw [hf, hg]; exact ih'
    · rw [hf, hg]; simp only
      rw [show (o, (0 : ℝ)) :: l.filterMap g = [(o, 0)] ++ l.filterMap g from rfl, rsum_append, ← ih']
      have : rsum so [(o, 0)] = 0 := by
        unfold rsum; rcases Bool.eq_false_or_eq_true (o == so) with h | h <;> simp [List.filter_cons, h]
      rw [this, zero_add]
    · rw [hf, hg]; simp only
      rw [show (o, p) :: l.filterMap f = [(o, p)] ++ l.filterMap f from rfl,
        show (o, kEval x p) :: l.filterMap g = [(o, kEval x p)] ++ l.filterMap g from rfl, ksum_append, rsum_append, ih']
      congr 1
      unfold ksum rsum; simp only [List.filter_cons, List.filter_nil]; split_ifs <;> simp

/-- the inner terms of `contrib` and `rcontrib` with the mask pair I as a parameter -/
def kJr (typ : Nat) (I : Nat × Nat) (a : Int) (Jl : Nat) (wr : List KPoly) (fac : KPoly) (Jr : Nat) :
    Option (Nat × KPoly) :=
  let p := wr.getD Jr []
  if p.isEmpty || Jr &&& I.2 != 0 then none else
  let Ml := I.1 ||| Jl
  let Mr := I.2 ||| Jr
  if (bitsOf Ml).length != (bitsOf Mr).length then none else
  let ok := if typ = 0 then !Ml.testBit 0 && !Mr.testBit 0 else Ml.testBit 0 && Mr.testBit 0
  if !ok then none else
  let ml := if typ = 0 then Ml else Ml - 1
  let mr := if typ = 0 then Mr else Mr - 1
  match outState ml mr with
  | none => none
  | some so =>
    if typ = 2 && so != 19 then none
    else some (so, kmul (scal (msgn I.1 Jl * msgn I.2 Jr * a) p) fac)

noncomputable def rJr (typ : Nat) (I : Nat × Nat) (a : Int) (Jl : Nat) (wr : List ℝ) (fac : ℝ) (Jr : Nat) :
    Option (Nat × ℝ) :=
  let p := wr.getD Jr 0
  if Jr &&& I.2 != 0 then none else
  let Ml := I.1 ||| Jl
  let Mr := I.2 ||| Jr
  if (bitsOf Ml).length != (bitsOf Mr).length then none else
  let ok := if typ = 0 then !Ml.testBit 0 && !Mr.testBit 0 else Ml.testBit 0 && Mr.testBit 0
  if !ok then none else
  let ml := if typ = 0 then Ml else Ml - 1
  let mr := if typ = 0 then Mr else Mr - 1
  match outState ml mr with
  | none => none
  | some so =>
    if typ = 2 && so != 19 then none
    else some (so, ((msgn I.1 Jl * msgn I.2 Jr * a : Int) : ℝ) * p * fac)

theorem contrib_eq (typ s : Nat) (wl : List Int) (wr : List KPoly) (fac : KPoly) :
    contrib typ s wl wr fac = (List.range 16).flatMap (fun Jl =>
      if wl.getD Jl 0 = 0 || Jl &&& (if typ = 0 then (0, 0) else inMasks s).1 != 0 then [] else
      (List.range 16).filterMap (kJr typ (if typ = 0 then (0, 0) else inMasks s) (wl.getD Jl 0) Jl wr fac)) := rfl

theorem rcontrib_eq (typ s : Nat) (wl : List Int) (wr : List ℝ) (fac : ℝ) :
    rcontrib typ s wl wr fac = (List.range 16).flatMap (fun Jl =>
      if wl.getD Jl 0 = 0 || Jl &&& (if typ = 0 then (0, 0) else inMasks s).1 != 0 then [] else
      (List.range 16).filterMap (rJr typ (if typ = 0 then (0, 0) else inMasks s) (wl.getD Jl 0) Jl wr fac)) := rfl

theorem jr_sem (x : Nat → ℝ) (S : List Nat) (a0 f : Nat) (typ : Nat) (I : Nat × Nat) (a : Int) (Jl : Nat)
    (wr : List KPoly) (fac : KPoly) (hwr : ∀ p ∈ wr, PG S a0 p) (hfac : PG S f fac) (haf : a0 + f ≤ 15) (Jr : Nat) :
    (kJr typ I a Jl wr fac Jr = none ∧ (rJr typ I a Jl (wr.map (kEval x)) (kEval x fac) Jr = none ∨
        ∃ o, rJr typ I a Jl (wr.map (kEval x)) (kEval x fac) Jr = some (o, 0))) ∨
      ∃ o p, kJr typ I a Jl wr fac Jr = some (o, p) ∧ rJr typ I a Jl (wr.map (kEval x)) (kEval x fac) Jr = some (o, kEval x p) := by
  unfold kJr rJr
  dsimp only
  rw [getD_kEval]
  by_cases hp : (wr.getD Jr []).isEmpty = true
  · have hz : kEval x (wr.getD Jr []) = 0 := by rw [List.isEmpty_iff.1 hp]; rfl
    left; refine ⟨by simp only [hp, Bool.true_or, ite_true], ?_⟩
    rw [hz]; simp only [mul_zero, zero_mul]
    split_ifs
    all_goals first
      | exact Or.inl rfl
      | (split
         · exact Or.inl rfl
         · split_ifs
           · exact Or.inl rfl
           · exact Or.inr ⟨_, rfl⟩)
  · have hp' : (wr.getD Jr []).isEmpty = false := by simpa using hp
    simp only [hp', Bool.false_or]
    split_ifs
    all_goals first
      | exact Or.inl ⟨rfl, Or.inl rfl⟩
      | (split
         · exact Or.inl ⟨rfl, Or.inl rfl⟩
         · split_ifs
           · exact Or.inl ⟨rfl, Or.inl rfl⟩
           · right
             refine ⟨_, _, rfl, ?_⟩
             have hs := PG_scal S a0 (msgn I.1 Jl * msgn I.2 Jr * a) _ (PG_getD S a0 wr hwr Jr)
             rw [kEval_kmul_of x S a0 f _ _ hs hfac haf, kEval_scal])

theorem jr_PG (S : List Nat) (a0 f : Nat) (typ : Nat) (I : Nat × Nat) (a : Int) (Jl : Nat)
    (wr : List KPoly) (fac : KPoly) (hwr : ∀ p ∈ wr, PG S a0 p) (hfac : PG S f fac) (haf : a0 + f ≤ 15) (Jr : Nat)
    (c : Nat × KPoly) (hc : kJr typ I a Jl wr fac Jr = some c) : PG S (a0 + f) c.2 := by
  unfold kJr at hc
  dsimp only at hc
  have hP : PG S a0 (wr[Jr]?.getD []) := by rw [← List.getD_eq_getElem?_getD]; exact PG_getD S a0 wr hwr Jr
  split_ifs at hc <;> (try split at hc) <;> (try split_ifs at hc) <;> (try (simp at hc; done))
  all_goals (simp only [Option.some.injEq] at hc; rw [← hc]
             exact (PG_kmul S a0 f _ _ (PG_scal S a0 _ _ (by first | exact hP | exact PG_getD S a0 wr hwr Jr)) hfac haf).1)

theorem contrib_sem (x : Nat → ℝ) (S : List Nat) (a f : Nat) (typ s : Nat) (wl : List Int) (wr : List KPoly)
    (fac : KPoly) (hwr : ∀ p ∈ wr, PG S a p) (hfac : PG S f fac) (haf : a + f ≤ 15) (so : Nat) :
    ksum x so (contrib typ s wl wr fac) = rsum so (rcontrib typ s wl (wr.map (kEval x)) (kEval x fac)) ∧
      ∀ c ∈ contrib typ s wl wr fac, PG S (a + f) c.2 := by
  rw [contrib_eq, rcontrib_eq]
  refine ⟨?_, ?_⟩
  · rw [ksum_flatMap, rsum_flatMap]; congr 1; apply List.map_congr_left; intro Jl _
    by_cases hc : (wl.getD Jl 0 = 0 || Jl &&& (if typ = 0 then (0, 0) else inMasks s).1 != 0) = true
    · rw [if_pos hc, if_pos hc]; simp [ksum, rsum]
    · rw [if_neg hc, if_neg hc]
      exact sum_filterMap x so _ _ _ (fun Jr _ => jr_sem x S a f typ _ _ Jl wr fac hwr hfac haf Jr)
  · intro c hc
    obtain ⟨Jl, -, hc⟩ := List.mem_flatMap.1 hc
    by_cases hb : (wl.getD Jl 0 = 0 || Jl &&& (if typ = 0 then (0, 0) else inMasks s).1 != 0) = true
    · rw [if_pos hb] at hc; simp at hc
    · rw [if_neg hb] at hc
      obtain ⟨Jr, -, hc⟩ := List.mem_filterMap.1 hc
      exact jr_PG S a f typ _ _ Jl wr fac hwr hfac haf Jr c hc

/-! ### collection and the letter -/

theorem collect_sem (x : Nat → ℝ) (cs : List (Nat × KPoly)) (so : Nat) (hso : so < 20) :
    kEval x ((collect cs).getD so []) = ksum x so cs := by
  unfold collect
  rw [List.getD_eq_getElem _ _ (by simpa using hso), List.getElem_map, List.getElem_range]
  induction cs with
  | nil => simp [ksum, kEval_nil]
  | cons c cs ih =>
    simp only [List.foldr]
    unfold ksum at ih ⊢
    rw [List.filter_cons]
    by_cases h : c.1 = so
    · rw [if_pos h, if_pos (by simpa using h), kEval_padd, ih]; simp
    · rw [if_neg h, if_neg (by simpa using h), ih]

theorem collect_PG (S : List Nat) (d : Nat) (cs : List (Nat × KPoly)) (h : ∀ c ∈ cs, PG S d c.2) :
    ∀ p ∈ collect cs, PG S d p := by
  intro p hp
  unfold collect at hp
  obtain ⟨so, -, rfl⟩ := List.mem_map.1 hp
  clear hp
  induction cs with
  | nil => intro u hu; simp at hu
  | cons c cs ih =>
    simp only [List.foldr]
    split_ifs
    · exact PG_kmerge S d _ _ (h c List.mem_cons_self) (ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')))
    · exact ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

/-- the sum of the entries (s, so) of a symbolic letter, evaluated -/
noncomputable def kEntry (x : Nat → ℝ) (L : List (Nat × Nat × KPoly)) (s so : Nat) : ℝ :=
  ((L.filter (fun e => e.1 == s && e.2.1 == so)).map (fun e => kEval x e.2.2)).sum

def lawFold (ch : List Col) : List Int := ch.foldl (fun acc c => wedgeLaw acc c.law) unitL
def facSum (ch : List Col) : Nat := ch.foldr (fun c a => c.fac + a) 0

/-- **the real letter**: the template computation over ℝ (rows evaluated at x, carrier factor W = x₁) -/
noncomputable def rLetter (typ : Nat) (vl : List (Nat × Nat)) (sh : Bool) (x : Nat → ℝ) (s so : Nat) : ℝ :=
  if s ∈ insOf typ then
    rsum so ((choices typ vl sh).flatMap (fun ch => rcontrib typ s (lawFold ch) (rRowsFold x ch) (x 1 ^ facSum ch)))
  else 0

theorem sum_ite_mem (l : List Nat) (hl : l.Nodup) (s : Nat) (F : Nat → ℝ) :
    (l.map (fun s' => if s' = s then F s' else 0)).sum = if s ∈ l then F s else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, ih hl.2, List.mem_cons]
    by_cases h : a = s
    · subst h; simp [hl.1]
    · simp [h, Ne.symm h]

theorem insOf_nodup (typ : Nat) : (insOf typ).Nodup := by
  unfold insOf; split_ifs
  · simp
  · exact List.nodup_range

theorem zip_range'_sum (x : Nat → ℝ) (so : Nat) : ∀ (row : List KPoly) (k : Nat),
    ((((List.range' k row.length).zip row).filter (fun q => q.1 == so)).map (fun q => kEval x q.2)).sum =
      if k ≤ so ∧ so < k + row.length then kEval x (row.getD (so - k) []) else 0
  | [], k => by simp
  | r :: row, k => by
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.filter_cons]
    have ih := zip_range'_sum x so row (k + 1)
    by_cases h : k = so
    · subst h
      have h0 : ¬ (k + 1 ≤ k ∧ k < k + 1 + row.length) := by omega
      rw [if_neg h0] at ih
      simp only [beq_self_eq_true, ite_true, List.map_cons, List.sum_cons, ih, add_zero, Nat.sub_self,
        List.getD_cons_zero]
      simp
    · rw [if_neg (by simpa using h), ih]
      by_cases h2 : k ≤ so ∧ so < k + (row.length + 1)
      · have h3 : k + 1 ≤ so ∧ so < k + 1 + row.length := by omega
        rw [if_pos h3, if_pos h2]
        obtain ⟨d, hd⟩ : ∃ d, so - k = d + 1 := ⟨so - k - 1, by omega⟩
        rw [hd, List.getD_cons_succ]; congr 2; omega
      · rw [if_neg (by omega), if_neg h2]

theorem kEntry_block (x : Nat → ℝ) (s' s so : Nat) (row : List KPoly) (hlen : row.length = 20) (hso : so < 20) :
    kEntry x (((List.range 20).zip row).filterMap (fun q => if q.2.isEmpty then none else some (s', q.1, q.2))) s so =
      if s' = s then kEval x (row.getD so []) else 0 := by
  have gen : ∀ l : List (Nat × KPoly), kEntry x (l.filterMap (fun q => if q.2.isEmpty then none else some (s', q.1, q.2)))
      s so = if s' = s then ((l.filter (fun q => q.1 == so)).map (fun q => kEval x q.2)).sum else 0 := by
    intro l
    induction l with
    | nil => simp [kEntry]
    | cons q l ih =>
      unfold kEntry at ih ⊢
      rw [List.filterMap_cons, List.filter_cons]
      by_cases he : q.2.isEmpty = true
      · rw [if_pos he]; simp only; rw [ih]
        have hz : kEval x q.2 = 0 := by rw [List.isEmpty_iff.1 he]; rfl
        split_ifs <;> simp [hz]
      · rw [if_neg he, List.filter_cons]
        try rw [List.filter_cons]
        dsimp only
        by_cases h1 : s' = s
        · subst h1
          by_cases h2 : q.1 = so
          · subst h2; simp only [beq_self_eq_true, Bool.and_self, ite_true, List.map_cons, List.sum_cons, ih]
          · have h2' : (q.1 == so) = false := by simpa using h2
            simp only [beq_self_eq_true, h2', Bool.and_false, Bool.false_eq_true, ite_false, ite_true, ih]
        · have h1' : (s' == s) = false := by simpa using h1
          simp only [h1', Bool.false_and, Bool.false_eq_true, ite_false, ih, h1]
  rw [gen, List.range_eq_range', ← hlen, zip_range'_sum x so row 0, hlen]
  simp [hso]

/-- the bounds of the column choices used by `symLetter_sem` -/
def ChoiceBounds (S : List Nat) (typ : Nat) (vl : List (Nat × Nat)) (sh : Bool) : Prop :=
  ∀ ch ∈ choices typ vl sh, ch.length ≤ 4 ∧ facSum ch ≤ 4 ∧ ∀ c ∈ ch, ∀ t ∈ c.row, PG S 1 t.2

/-- **evaluation of the symbolic letter = the real letter**, and the key invariant of its entries -/
theorem symLetter_sem (x : Nat → ℝ) (S : List Nat) (hS1 : 1 ∈ S) (typ : Nat) (vl : List (Nat × Nat)) (sh : Bool)
    (hB : ChoiceBounds S typ vl sh) :
    (∀ s so, so < 20 → kEntry x (symLetter typ vl sh) s so = rLetter typ vl sh x s so) ∧
      ∀ e ∈ symLetter typ vl sh, PG S 8 e.2.2 := by
  -- the contributions of one choice
  have hch : ∀ ch ∈ choices typ vl sh, ∀ s so,
      ksum x so (contrib typ s (lawFold ch) (ch.foldl (fun acc c => wedgeRow acc c.row) unitR) (wpow (facSum ch))) =
        rsum so (rcontrib typ s (lawFold ch) (rRowsFold x ch) (x 1 ^ facSum ch)) ∧
      ∀ c ∈ contrib typ s (lawFold ch) (ch.foldl (fun acc c => wedgeRow acc c.row) unitR) (wpow (facSum ch)),
        PG S 8 c.2 := by
    intro ch hc s so
    obtain ⟨hl, hf, hr⟩ := hB ch hc
    have hfold := fold_sem x S ch unitR 0 (unitR_PG S) hr (by omega)
    have hw := wpow_sound x S hS1 (facSum ch) (by omega)
    have hcs := contrib_sem x S (0 + ch.length) (facSum ch) typ s (lawFold ch) _ _ hfold.2 hw.1 (by omega) so
    rw [hfold.1, unitR_sem, hw.2] at hcs
    exact ⟨hcs.1, fun c hc' => PG_mono S _ 8 _ (hcs.2 c hc') (by omega)⟩
  have hblock : ∀ s, (∀ so, so < 20 → kEval x ((collect ((choices typ vl sh).flatMap (fun ch =>
        contrib typ s (lawFold ch) (ch.foldl (fun acc c => wedgeRow acc c.row) unitR) (wpow (facSum ch))))).getD so []) =
        rsum so ((choices typ vl sh).flatMap (fun ch => rcontrib typ s (lawFold ch) (rRowsFold x ch) (x 1 ^ facSum ch)))) ∧
      ∀ p ∈ collect ((choices typ vl sh).flatMap (fun ch =>
        contrib typ s (lawFold ch) (ch.foldl (fun acc c => wedgeRow acc c.row) unitR) (wpow (facSum ch)))), PG S 8 p := by
    intro s
    refine ⟨fun so hso => ?_, ?_⟩
    · rw [collect_sem x _ so hso, ksum_flatMap, rsum_flatMap]; congr 1
      apply List.map_congr_left; intro ch hc; exact (hch ch hc s so).1
    · apply collect_PG; intro c hc
      obtain ⟨ch, hc1, hc2⟩ := List.mem_flatMap.1 hc
      exact (hch ch hc1 s 0).2 c hc2
  have hsym : symLetter typ vl sh = (insOf typ).flatMap (fun s =>
      ((List.range 20).zip (collect ((choices typ vl sh).flatMap (fun ch =>
        contrib typ s (lawFold ch) (ch.foldl (fun acc c => wedgeRow acc c.row) unitR) (wpow (facSum ch)))))).filterMap
        (fun q => if q.2.isEmpty then none else some (s, q.1, q.2))) := by
    unfold symLetter lawFold facSum; simp only [List.flatMap_map]
  refine ⟨fun s so hso => ?_, ?_⟩
  · rw [hsym]
    have hflat : ∀ (l : List Nat) (F : Nat → List (Nat × Nat × KPoly)),
        kEntry x (l.flatMap F) s so = (l.map (fun s' => kEntry x (F s') s so)).sum := by
      intro l F; induction l with
      | nil => simp [kEntry]
      | cons a l ih =>
        rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
        unfold kEntry; rw [List.filter_append, List.map_append, List.sum_append]
    rw [hflat]
    have hone : ∀ s', kEntry x (((List.range 20).zip (collect ((choices typ vl sh).flatMap (fun ch =>
        contrib typ s' (lawFold ch) (ch.foldl (fun acc c => wedgeRow acc c.row) unitR) (wpow (facSum ch)))))).filterMap
          (fun q => if q.2.isEmpty then none else some (s', q.1, q.2))) s so =
        if s' = s then kEval x ((collect ((choices typ vl sh).flatMap (fun ch =>
          contrib typ s' (lawFold ch) (ch.foldl (fun acc c => wedgeRow acc c.row) unitR) (wpow (facSum ch))))).getD so [])
        else 0 := by
      intro s'
      rw [kEntry_block x s' s so _ (by simp [collect]) hso]
    rw [List.map_congr_left (fun s' _ => hone s'), sum_ite_mem _ (insOf_nodup typ) s]
    unfold rLetter
    split_ifs
    · exact (hblock s).1 so hso
    · rfl
  · intro e he
    rw [hsym] at he
    obtain ⟨s, -, he⟩ := List.mem_flatMap.1 he
    obtain ⟨q, hq, he⟩ := List.mem_filterMap.1 he
    split_ifs at he
    simp only [Option.some.injEq] at he; subst he
    exact (hblock s).2 q.2 (List.of_mem_zip hq).2

/-! ### the bounds hold for all local monomials -/

/-- the variables that may occur: W, the position blocks, and t when translated -/
def allowedVars (typ : Nat) (vl : List (Nat × Nat)) (sh : Bool) : List Nat :=
  1 :: ((groups typ vl).flatten ++ (if sh then [12, 13] else []))

theorem PG_dd (S : List Nat) (typ i r : Nat) (sh : Bool) (hy : yv i r ∈ S) (hy' : yv i r < NV)
    (hk : typ ≠ 2 → kv r ∈ S ∧ kv r < NV) (ht : typ = 2 → sh = true → 12 + r ∈ S ∧ 12 + r < NV) :
    PG S 1 (dd typ i r sh) := by
  unfold dd
  split_ifs with h2 hsh
  · exact PG_kmerge S 1 _ _ (PG_vP S _ hy' hy) (PG_vP S _ (ht h2 hsh).2 (ht h2 hsh).1)
  · exact PG_vP S _ hy' hy
  · exact PG_kmerge S 1 _ _ (PG_vP S _ hy' hy) (PG_kneg S 1 _ (PG_vP S _ (hk h2).2 (hk h2).1))

theorem PG_key0 (S : List Nat) (d : Nat) (c : Int) : PG S d [(c, 0)] := by
  intro u hu; simp at hu; subst hu; exact good_zero S d

/-- the rows of every column are packed polynomials of degree ≤ 1 in the allowed variables -/
theorem cols_rows (S : List Nat) (typ k i : Nat) (sh : Bool) (hk6 : k ≤ 6)
    (hy : k ≤ 3 → ∀ r < (if typ = 0 then 1 else 2), yv i r ∈ S ∧ yv i r < NV)
    (hk : typ ≠ 2 → ∀ r < (if typ = 0 then 1 else 2), kv r ∈ S ∧ kv r < NV) (ht : sh = true → ∀ r < 2, 12 + r ∈ S ∧ 12 + r < NV) :
    ∀ c ∈ cols typ k i sh, (∀ t ∈ c.row, PG S 1 t.2) ∧ c.fac ≤ 1 := by
  have hdd : k ≤ 3 → ∀ r < (if typ = 0 then 1 else 2), PG S 1 (dd typ i r sh) := by
    intro hk3 r hr
    have hr2 : r < 2 := by split_ifs at hr <;> omega
    exact PG_dd S typ i r sh (hy hk3 r hr).1 (hy hk3 r hr).2 (fun h => hk h r hr) (fun _ hs => ht hs r hr2)
  have hdd2 : k ≤ 3 → typ ≠ 0 → ∀ r < 2, PG S 1 (dd 2 i r sh) := by
    intro hk3 h0 r hr
    have hr' : r < (if typ = 0 then 1 else 2) := by rw [if_neg h0]; exact hr
    exact PG_dd S 2 i r sh (hy hk3 r hr').1 (hy hk3 r hr').2 (fun h => absurd rfl h) (fun _ hs => ht hs r hr)
  have hform : k ≤ 3 → ∀ t ∈ formRow typ i sh, PG S 1 t.2 := by
    intro hk3 t ht'
    unfold formRow at ht'
    rcases typ with _ | _ | typ
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
      rcases ht' with rfl | rfl | rfl
      · exact PG_one S 1
      · exact hdd hk3 0 (by simp)
      · exact PG_kneg S 1 _ (hdd hk3 0 (by simp))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
      rcases ht' with rfl | rfl | rfl | rfl
      · exact PG_one S 1
      · exact hdd hk3 0 (by simp)
      · exact hdd hk3 1 (by simp)
      · exact PG_kmerge S 1 _ _ (PG_kneg S 1 _ (hdd hk3 0 (by simp))) (PG_kneg S 1 _ (hdd hk3 1 (by simp)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
      rcases ht' with rfl | rfl | rfl | rfl | rfl
      · exact PG_one S 1
      · exact PG_key0 S 1 (-1)
      · exact hdd2 hk3 (by omega) 0 (by omega)
      · exact hdd2 hk3 (by omega) 1 (by omega)
      · exact PG_kmerge S 1 _ _ (PG_kneg S 1 _ (hdd2 hk3 (by omega) 0 (by omega)))
          (PG_kneg S 1 _ (hdd2 hk3 (by omega) 1 (by omega)))
  intro c hc
  unfold cols at hc
  split_ifs at hc with h4 h5 h6 h0
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  · subst hc; exact ⟨fun t ht' => by simp at ht'; subst ht'; exact PG_one S 1, by simp⟩
  · subst hc; exact ⟨fun t ht' => by simp at ht'; subst ht'; exact PG_one S 1, by simp⟩
  · subst hc; exact ⟨fun t ht' => by simp at ht'; subst ht'; exact PG_one S 1, by simp⟩
  · subst hc; exact ⟨hform (by omega), by simp⟩
  · rcases hc with rfl | rfl
    · refine ⟨fun t ht' => ?_, by simp⟩
      rcases List.mem_append.1 ht' with h | h
      · exact hform (by omega) t h
      · simp at h; subst h; exact PG_one S 1
    · exact ⟨fun t ht' => by simp at ht'; subst ht'; exact PG_one S 1, by simp⟩

theorem mem_prodL {α : Type} : ∀ (Ls : List (List α)) (l : List α), l ∈ prodL Ls → List.Forall₂ (· ∈ ·) l Ls
  | [], l, h => by simp [prodL] at h; subst h; exact List.Forall₂.nil
  | L :: Ls, l, h => by
    simp only [prodL, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a, ha, l', hl', rfl⟩ := h
    exact List.Forall₂.cons ha (mem_prodL Ls l' hl')

def powSum (vl : List (Nat × Nat)) : Nat := vl.foldr (fun q a => q.2 + a) 0

theorem choices_struct (typ : Nat) (vl : List (Nat × Nat)) (sh : Bool) (ch : List Col) (hch : ch ∈ choices typ vl sh)
    (hp : ∀ q ∈ vl, 1 ≤ q.2 ∧ q.2 ≤ 2) :
    ch.length ≤ powSum vl ∧ ∀ c ∈ ch, ∃ q ∈ vl.zipIdx, c ∈ cols typ q.1.1 q.2 sh := by
  unfold choices at hch
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hch
  have hF := mem_prodL _ l hl
  -- induction along the variables
  have key : ∀ (qs : List ((Nat × Nat) × Nat)) (l : List (List Col)), (∀ q ∈ qs, 1 ≤ q.1.2 ∧ q.1.2 ≤ 2) →
      List.Forall₂ (· ∈ ·) l (qs.map (fun q => let cs := cols typ q.1.1 q.2 sh
        if q.1.2 = 2 then [cs] else cs.map (fun c => [c]))) →
      l.flatten.length ≤ (qs.map (fun q => q.1.2)).sum ∧ ∀ c ∈ l.flatten, ∃ q ∈ qs, c ∈ cols typ q.1.1 q.2 sh := by
    intro qs
    induction qs with
    | nil => intro l _ h; cases h; simp
    | cons q qs ih =>
      intro l hq h
      cases h with
      | cons hg hrest =>
        rename_i g l'
        obtain ⟨ih1, ih2⟩ := ih l' (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) hrest
        have hq0 := hq q List.mem_cons_self
        have hgl : g.length ≤ q.1.2 ∧ ∀ c ∈ g, c ∈ cols typ q.1.1 q.2 sh := by
          simp only at hg
          split_ifs at hg with h2
          · simp at hg; subst hg
            refine ⟨?_, fun c hc => hc⟩
            unfold cols; split_ifs <;> simp <;> omega
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
            exact ⟨by simp; omega, fun c' hc' => by simp at hc'; subst hc'; exact hc⟩
        refine ⟨by simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons]; omega, ?_⟩
        intro c hc
        rcases List.mem_append.1 hc with h | h
        · exact ⟨q, List.mem_cons_self, hgl.2 c h⟩
        · obtain ⟨q', hq', hc'⟩ := ih2 c h; exact ⟨q', List.mem_cons_of_mem _ hq', hc'⟩
  have hqs : ∀ q ∈ vl.zipIdx, 1 ≤ q.1.2 ∧ q.1.2 ≤ 2 := fun q hq => hp q.1 (List.fst_mem_of_mem_zipIdx hq)
  obtain ⟨k1, k2⟩ := key vl.zipIdx l hqs hF
  refine ⟨?_, k2⟩
  have : (vl.zipIdx.map (fun q => q.1.2)).sum = powSum vl := by
    unfold powSum
    rw [show vl.zipIdx.map (fun q => q.1.2) = vl.map Prod.snd by
      rw [show (fun q : (Nat × Nat) × Nat => q.1.2) = Prod.snd ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]]
    clear hch hl hF k1 k2 key hqs hp
    induction vl with
    | nil => rfl
    | cons q vl ih => simp only [List.map_cons, List.sum_cons, List.foldr]; rw [ih]
  omega

end EL.LGen
