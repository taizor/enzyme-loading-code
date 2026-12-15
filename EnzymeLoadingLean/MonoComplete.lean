/-
  Phase 08 (B1): completeness of the local monomials, and the exterior zero facts behind the rule.

  * `monomials_complete`: every admissible combination — a list of at most 4 kinds of the tier type with X and the
    free parts at most once (`validMs`), and any choice of doubled complex kinds that occur at least twice — gives a
    variable list in `monomials` (the order of the kinds does not matter: `mkVl` depends on the counts only);
  * `law_repeat_zero`: two columns whose laws are the same basis vector (X and uT have law U, uK law K, uP law P) give a
    zero law wedge wherever they stand in the choice — this is why X and the free parts occur at most once;
  * `law_five_zero`: the law wedge of 5 or more columns vanishes (the law space has dimension 4) — no letter has more than
    4 columns.
  The rule itself (which species give which column templates) is taken from the frozen code; its derivation from the
  network is not formalized here (S55-NETWORK-LINK).
-/
import EnzymeLoadingLean.Glue

namespace EL.LGen

/-! ### enumeration -/

def allLists (ks : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | s + 1 => ks.flatMap (fun k => (allLists ks s).map (k :: ·))

theorem mem_allLists (ks : List Nat) : ∀ (ms : List Nat), (∀ k ∈ ms, k ∈ ks) → ms ∈ allLists ks ms.length
  | [], _ => by simp [allLists]
  | k :: ms, h => by
    simp only [List.length_cons, allLists, List.mem_flatMap, List.mem_map]
    exact ⟨k, h k List.mem_cons_self, ms, mem_allLists ks ms (fun k' hk' => h k' (List.mem_cons_of_mem _ hk')), rfl⟩

/-- every admissible list of kinds has a combination with replacement with the same counts -/
def cwrCovers (t s : Nat) : Bool :=
  (allLists (kindsOf t) s).all (fun ms => !validMs ms ||
    ((cwr (kindsOf t) s).filter validMs).any (fun ms' => (kindsOf t).all (fun k => ms'.count k == ms.count k)))

theorem cwr_covers_0 : ∀ s < 5, cwrCovers 0 s = true := by decide +kernel
theorem cwr_covers_1 : ∀ s < 5, cwrCovers 1 s = true := by decide +kernel
theorem cwr_covers_2 : ∀ s < 5, cwrCovers 2 s = true := by decide +kernel

theorem mkVl_counts (t : Nat) (ms ms' : List Nat) (dbl : List Bool)
    (h : ∀ k ∈ kindsOf t, ms'.count k = ms.count k) : mkVl t ms' dbl = mkVl t ms dbl := by
  unfold mkVl; apply List.flatMap_congr; intro k hk; rw [h k hk]

/-- **completeness of the local monomials** -/
theorem monomials_complete (t : Nat) (ht : t < 3) (ms : List Nat) (hlen : ms.length ≤ 4)
    (hk : ∀ k ∈ ms, k ∈ kindsOf t) (hv : validMs ms = true) (dbl : List Bool)
    (hd : List.Forall₂ (fun k b => b = true → 2 ≤ ms.count k) (cpxOf t) dbl) :
    mkVl t ms dbl ∈ monomials t := by
  have hc : cwrCovers t ms.length = true := by
    interval_cases t
    exacts [cwr_covers_0 _ (by omega), cwr_covers_1 _ (by omega), cwr_covers_2 _ (by omega)]
  have := List.all_eq_true.1 hc ms (mem_allLists _ ms hk)
  rw [hv] at this
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.all_eq_true, beq_iff_eq] at this
  obtain ⟨ms', hms', hcnt⟩ := this
  unfold monomials
  refine List.mem_flatMap.2 ⟨ms.length, List.mem_range.2 (by omega), List.mem_flatMap.2 ⟨ms', hms', ?_⟩⟩
  rw [List.mem_map]
  refine ⟨dbl, prodL_of_forall₂ _ _ ?_, mkVl_counts t ms ms' dbl hcnt⟩
  have : ∀ (ks : List Nat) (bs : List Bool), (∀ k ∈ ks, k ∈ kindsOf t) →
      List.Forall₂ (fun k b => b = true → 2 ≤ ms.count k) ks bs →
      List.Forall₂ (· ∈ ·) bs (ks.map (fun k => if 2 ≤ ms'.count k then [false, true] else [false])) := by
    intro ks bs hks h
    induction h with
    | nil => exact List.Forall₂.nil
    | @cons k b ks' bs' hb _ ih =>
      refine List.Forall₂.cons ?_ (ih (fun k' h' => hks k' (List.mem_cons_of_mem _ h')))
      show b ∈ (if 2 ≤ List.count k ms' then [false, true] else [false])
      rw [hcnt k (hks k List.mem_cons_self)]
      cases b
      · split_ifs <;> simp
      · rw [if_pos (hb rfl)]; simp
  exact this (cpxOf t) dbl (fun k hk' => List.mem_of_mem_filter hk') hd

/-! ### zero facts of the law wedge -/

def nzAt (cur : List Int) (P : Nat → Prop) : Prop := ∀ m < 16, cur.getD m 0 ≠ 0 → P m

theorem wedgeLaw_getD (cur : List Int) (v : List (Nat × Int)) (m : Nat) (hm : m < 16) :
    (wedgeLaw cur v).getD m 0 = v.foldr (fun t acc =>
      if m.testBit t.1 then acc + sgn (m - 2 ^ t.1) t.1 * cur.getD (m - 2 ^ t.1) 0 * t.2 else acc) 0 := by
  unfold wedgeLaw
  rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map, List.getElem_range]

theorem foldr_ne_zero (cur : List Int) (m : Nat) : ∀ v : List (Nat × Int),
    v.foldr (fun t acc => if m.testBit t.1 then acc + sgn (m - 2 ^ t.1) t.1 * cur.getD (m - 2 ^ t.1) 0 * t.2 else acc) 0 ≠ 0 →
      ∃ t ∈ v, m.testBit t.1 = true ∧ cur.getD (m - 2 ^ t.1) 0 ≠ 0
  | [], h => by simp at h
  | t :: v, h => by
    simp only [List.foldr] at h
    by_cases hb : m.testBit t.1 = true
    · rw [if_pos hb] at h
      by_cases hc : cur.getD (m - 2 ^ t.1) 0 = 0
      · rw [hc, mul_zero, zero_mul, add_zero] at h
        obtain ⟨t', ht', h'⟩ := foldr_ne_zero cur m v h
        exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩
      · exact ⟨t, List.mem_cons_self, hb, hc⟩
    · rw [if_neg hb] at h
      obtain ⟨t', ht', h'⟩ := foldr_ne_zero cur m v h
      exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

theorem bits_facts : ∀ m : Fin 16, ∀ b : Fin 4, m.val.testBit b.val = true →
    (bitsOf (m.val - 2 ^ b.val)).length + 1 = (bitsOf m.val).length ∧ (m.val - 2 ^ b.val).testBit b.val = false ∧
      (∀ b' : Fin 4, (m.val - 2 ^ b.val).testBit b'.val = true → m.val.testBit b'.val = true) ∧ m.val - 2 ^ b.val < 16 := by
  decide +kernel

theorem bitsOf_le : ∀ m : Fin 16, (bitsOf m.val).length ≤ 4 := by decide +kernel

/-- the masks of a wedge grow: if every nonzero mask has bit b, so has every nonzero mask after one more column -/
theorem wedgeLaw_keep (cur : List Int) (v : List (Nat × Int)) (hv : ∀ t ∈ v, t.1 < 4) (b : Nat) (hb : b < 4)
    (h : nzAt cur (fun m => m.testBit b = true)) : nzAt (wedgeLaw cur v) (fun m => m.testBit b = true) := by
  intro m hm hne
  rw [wedgeLaw_getD _ _ _ hm] at hne
  obtain ⟨t, ht, hbit, hc⟩ := foldr_ne_zero cur m v hne
  have hf := bits_facts ⟨m, hm⟩ ⟨t.1, hv t ht⟩ hbit
  simp only at hf
  exact hf.2.2.1 ⟨b, hb⟩ (h _ hf.2.2.2 hc)

/-- after a column with law the basis vector b, every nonzero mask has bit b -/
theorem wedgeLaw_basis (cur : List Int) (b : Nat) (hb : b < 4) (a : Int) :
    nzAt (wedgeLaw cur [(b, a)]) (fun m => m.testBit b = true) := by
  intro m hm hne
  rw [wedgeLaw_getD _ _ _ hm] at hne
  obtain ⟨t, ht, hbit, -⟩ := foldr_ne_zero cur m _ hne
  simp at ht; subst ht; exact hbit

/-- a second column with the same basis law gives zero -/
theorem wedgeLaw_basis_zero (cur : List Int) (b : Nat) (hb : b < 4) (a : Int)
    (h : nzAt cur (fun m => m.testBit b = true)) : nzAt (wedgeLaw cur [(b, a)]) (fun _ => False) := by
  intro m hm hne
  rw [wedgeLaw_getD _ _ _ hm] at hne
  obtain ⟨t, ht, hbit, hc⟩ := foldr_ne_zero cur m _ hne
  simp at ht; subst ht
  have hf := bits_facts ⟨m, hm⟩ ⟨b, hb⟩ hbit
  simp only at hf
  have h' : (m - 2 ^ b).testBit b = true := h _ hf.2.2.2 hc
  rw [hf.2.1] at h'; exact Bool.false_ne_true h'

theorem nz_false_keep (cur : List Int) (v : List (Nat × Int)) (h : nzAt cur (fun _ => False)) :
    nzAt (wedgeLaw cur v) (fun _ => False) := by
  intro m hm hne
  rw [wedgeLaw_getD _ _ _ hm] at hne
  obtain ⟨t, -, hbit, hc⟩ := foldr_ne_zero cur m v hne
  have hlt : m - 2 ^ t.1 < 16 := (Nat.sub_le m _).trans_lt hm
  exact h _ hlt hc

theorem fold_keep (laws : List (List (Nat × Int))) (hv : ∀ v ∈ laws, ∀ t ∈ v, t.1 < 4) (b : Nat) (hb : b < 4)
    (cur : List Int) (h : nzAt cur (fun m => m.testBit b = true)) :
    nzAt (laws.foldl wedgeLaw cur) (fun m => m.testBit b = true) := by
  induction laws generalizing cur with
  | nil => exact h
  | cons v laws ih =>
    exact ih (fun v' h' => hv v' (List.mem_cons_of_mem _ h')) _ (wedgeLaw_keep cur v (hv v List.mem_cons_self) b hb h)

theorem fold_false (laws : List (List (Nat × Int))) (cur : List Int) (h : nzAt cur (fun _ => False)) :
    nzAt (laws.foldl wedgeLaw cur) (fun _ => False) := by
  induction laws generalizing cur with
  | nil => exact h
  | cons v laws ih => exact ih _ (nz_false_keep cur v h)

/-- **repeated basis law ⇒ zero law wedge**, wherever the two columns stand -/
theorem law_repeat_zero (pre mid post : List (List (Nat × Int))) (b : Nat) (hb : b < 4) (a a' : Int)
    (hv : ∀ v ∈ pre ++ mid ++ post, ∀ t ∈ v, t.1 < 4) :
    nzAt ((pre ++ [(b, a)] :: mid ++ [(b, a')] :: post).foldl wedgeLaw unitL) (fun _ => False) := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
  apply fold_false
  apply wedgeLaw_basis_zero _ b hb a'
  apply fold_keep mid (fun v h => hv v (by simp [h])) b hb
  exact wedgeLaw_basis _ b hb a

/-- the nonzero masks after j columns have j bits -/
theorem fold_grade (laws : List (List (Nat × Int))) (hv : ∀ v ∈ laws, ∀ t ∈ v, t.1 < 4) (cur : List Int) (j : Nat)
    (h : nzAt cur (fun m => (bitsOf m).length = j)) :
    nzAt (laws.foldl wedgeLaw cur) (fun m => (bitsOf m).length = j + laws.length) := by
  induction laws generalizing cur j with
  | nil => simpa using h
  | cons v laws ih =>
    have h1 : nzAt (wedgeLaw cur v) (fun m => (bitsOf m).length = j + 1) := by
      intro m hm hne
      rw [wedgeLaw_getD _ _ _ hm] at hne
      obtain ⟨t, ht, hbit, hc⟩ := foldr_ne_zero cur m v hne
      have hf := bits_facts ⟨m, hm⟩ ⟨t.1, hv v List.mem_cons_self t ht⟩ hbit
      simp only at hf
      rw [← hf.1, h _ hf.2.2.2 hc]
    have := ih (fun v' h' => hv v' (List.mem_cons_of_mem _ h')) _ (j + 1) h1
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem unitL_grade : nzAt unitL (fun m => (bitsOf m).length = 0) := by
  intro m hm hne; unfold unitL at hne
  rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map, List.getElem_range] at hne
  split_ifs at hne with h
  · subst h; rfl
  · exact absurd rfl hne

/-- **five or more columns: zero law wedge** -/
theorem law_five_zero (laws : List (List (Nat × Int))) (hv : ∀ v ∈ laws, ∀ t ∈ v, t.1 < 4) (hl : 5 ≤ laws.length) :
    nzAt (laws.foldl wedgeLaw unitL) (fun _ => False) := by
  intro m hm hne
  have := fold_grade laws hv unitL 0 unitL_grade m hm hne
  have := bitsOf_le ⟨m, hm⟩
  simp at this; omega

end EL.LGen
