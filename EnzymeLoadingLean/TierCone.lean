/-
  Phase 44: Lemma S52 without global determinants, part 5: the selections of `TierExpand` are the local monomials of
  `EL.LGen.monomials` (one finite check over the words of at most four symbols), so the transfer of a tier matrix is a
  nonnegative combination of local letters at the positions of the tier (`tier_cone`).  A position is any point p with
  p + c ∈ n Δ₁, c the common translation of the tier (`HP n c`): the complexes of one step may have different ratios.
-/
import EnzymeLoadingLean.TierExpand
import EnzymeLoadingLean.GenRed2

set_option Elab.async false

namespace EL.Mn
open EL EL.LGen EL.TierLink EL.Hull

/-! ### the finite check -/

def alph (typ : ℕ) : List (ℕ × ℕ) := (kindsOf typ).flatMap (fun k => if cpx k then [(k, 1), (k, 2)] else [(k, 1)])
def key (s : ℕ × ℕ) : ℕ := 3 * s.1 + (if s.2 = 2 then 0 else 1)
def badW (vl : List (ℕ × ℕ)) : Bool := vl.any (fun s => (uniqK s.1 || s.2 == 2) && decide (2 ≤ vl.count s))
def srt (vl : List (ℕ × ℕ)) : List (ℕ × ℕ) := vl.insertionSort (fun a b => key a ≤ key b)
def wordsOK (typ n : ℕ) : Bool := (prodL (List.replicate n (alph typ))).all (fun vl =>
  decide (4 < (vl.map (fun s => s.2)).sum) || badW vl || (monomials typ).contains (srt vl))

set_option maxRecDepth 100000 in
theorem words_ok : ∀ typ < 3, ∀ n < 5, wordsOK typ n = true := by decide +kernel

theorem mem_prodL_replicate {α : Type} (A : List α) : ∀ l : List α, (∀ a ∈ l, a ∈ A) → l ∈ prodL (List.replicate l.length A)
  | [], _ => by simp [prodL]
  | a :: l, h => by
    simp only [List.length_cons, List.replicate_succ, prodL, List.mem_flatMap, List.mem_map]
    exact ⟨a, h a List.mem_cons_self, l, mem_prodL_replicate A l (fun b hb => h b (List.mem_cons_of_mem _ hb)), rfl⟩

/-! ### the columns of the templates -/

theorem cols_ok (typ k i : ℕ) (sh : Bool) : ∀ c ∈ cols typ k i sh, colOK c := by
  have hr : route typ k < 4 := by unfold route; split_ifs <;> norm_num
  have hf : ∀ t ∈ formRow typ i sh, t.1 < 4 := by
    intro t ht; unfold formRow at ht
    split at ht <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    · rcases ht with rfl | rfl | rfl <;> norm_num
    · rcases ht with rfl | rfl | rfl | rfl <;> norm_num
    · rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num
  intro c hc
  unfold cols at hc
  split_ifs at hc <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  · subst hc; constructor <;> (intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; norm_num)
  · subst hc; constructor <;> (intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; norm_num)
  · subst hc; constructor <;> (intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; norm_num)
  · subst hc; exact ⟨by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; norm_num, hf⟩
  · rcases hc with rfl | rfl
    · refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl; · norm_num
        · exact hr
      · rcases List.mem_append.1 ht with h | h
        · exact hf t h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hr
    · constructor <;> (intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; exact hr)

theorem mem_prodL {α : Type} : ∀ (Ls : List (List α)) (l : List α), l ∈ prodL Ls → ∀ a ∈ l, ∃ L ∈ Ls, a ∈ L
  | [], l, h, a, ha => by simp [prodL] at h; subst h; simp at ha
  | L :: Ls, l, h, a, ha => by
    simp only [prodL, List.mem_flatMap, List.mem_map] at h
    obtain ⟨b, hb, r, hr, rfl⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨L, List.mem_cons_self, hb⟩
    · obtain ⟨L', h1, h2⟩ := mem_prodL Ls r hr a ha; exact ⟨L', List.mem_cons_of_mem _ h1, h2⟩

theorem choices_ok (typ : ℕ) (vl : List (ℕ × ℕ)) : ∀ ch ∈ choices typ vl false, ∀ c ∈ ch, colOK c := by
  intro ch hch c hc
  unfold choices at hch
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hch
  obtain ⟨a, ha, hca⟩ := List.mem_flatten.1 hc
  obtain ⟨L, hL, haL⟩ := mem_prodL _ _ hl a ha
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hL
  dsimp only at haL
  split_ifs at haL
  · rw [List.mem_singleton] at haL; subst haL; exact cols_ok _ _ _ _ c hca
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 haL
    rw [List.mem_singleton] at hca; subst hca; exact cols_ok _ _ _ _ _ hc'

/-! ### a sorted selection is a letter -/

/-- the positions of a tier of size n with the common translation c -/
def HP (n : ℕ) (c : Row) : Type := {p : Row // tri n (p + c)}
def HP.o (n : ℕ) (c : Row) : HP n c := ⟨-c, by simp [tri]⟩
def hpos {n : ℕ} {c : Row} (b : HP n c) : Row := b.1
/-- the slot vector of the positions σ (slots 0..3) and κ = kap -/
noncomputable def slotV {n : ℕ} {c : Row} (W : ℝ) (σ : ℕ → HP n c) (kap : Row) : ℕ → ℝ := fun v =>
  if v = 0 then (n : ℝ) else if v = 1 then W
  else if 2 ≤ v ∧ v < 10 then (if v % 2 = 0 then (hpos (σ ((v - 2) / 2))).1 else (hpos (σ ((v - 2) / 2))).2)
  else if v = 10 then kap.1 else if v = 11 then kap.2 else 0
theorem slotV_y {n : ℕ} {c : Row} (W : ℝ) (σ : ℕ → HP n c) (kap : Row) (s : ℕ) (hs : s ≤ 3) :
    slotV W σ kap (2 + 2 * s) = (hpos (σ s)).1 ∧ slotV W σ kap (3 + 2 * s) = (hpos (σ s)).2 := by
  have h1 : (2 + 2 * s - 2) / 2 = s := by omega
  have h2 : (3 + 2 * s - 2) / 2 = s := by omega
  constructor
  · simp only [slotV]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega), h1]
  · simp only [slotV]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega), h2]
theorem slotV_k {n : ℕ} {c : Row} (W : ℝ) (σ : ℕ → HP n c) (kap : Row) :
    slotV W σ kap (2 + 2 * 4) = kap.1 ∧ slotV W σ kap (3 + 2 * 4) = kap.2 := by constructor <;> simp [slotV]

section
variable {n : ℕ} {c : Row} (typ : ℕ) (ht : typ < 3) (W : ℝ) (kap : Row)

def sy (q : Sp (HP n c) × ℕ) : ℕ × ℕ := (q.1.1, q.2)
/-- the slot selection of a list of species -/
def slotsOf (sel : List (Sp (HP n c) × ℕ)) (i : ℕ) : HP n c := (sel.getD i ((0, HP.o n c, 0), 1)).1.2.1

include ht in
theorem choices_sel (sel : List (Sp (HP n c) × ℕ)) (hl : sel.length ≤ 4) :
    (choices typ (sel.map sy) false).map (List.map (rc (slotV W (slotsOf sel) kap))) =
      (prodL (sel.map (chs typ hpos kap))).map List.flatten := by
  set x := slotV W (slotsOf sel) kap with hx
  have h1 : ((sel.map sy).zipIdx.map (fun q => let cs := cols typ q.1.1 q.2 false; if q.1.2 = 2 then [cs] else cs.map (fun c => [c]))).map
      (List.map (List.map (rc x))) = sel.map (chs typ hpos kap) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.length_map] at hi'
      have hi3 : i ≤ 3 := by omega
      have hc := cols_rc typ sel[i].1.1 i ht hi3 x
      obtain ⟨e1, e2⟩ := slotV_y W (slotsOf sel) kap i hi3
      have es : slotsOf sel i = sel[i].1.2.1 := by unfold slotsOf; rw [List.getD_eq_getElem _ _ hi']
      have hkk := slotV_k W (slotsOf sel) kap
      have e3 : x 10 = kap.1 := hkk.1
      have e4 : x 11 = kap.2 := hkk.2
      rw [← hx] at e1 e2
      rw [e1, e2, e3, e4, es] at hc
      simp only [List.getElem_map, List.getElem_zipIdx, sy, zero_add, chs]
      split_ifs
      · simp only [List.map_cons, List.map_nil, hc]
      · rw [← hc]; simp [List.map_map, Function.comp_def]
  rw [← h1, prodL_map]
  unfold choices
  simp only [List.map_map]
  apply List.map_congr_left; intro l _
  simp [Function.comp, List.map_flatten]

theorem ext_lsum {α : Type} (L : List α) (f : α → ℕ → ℕ → ℝ) (s so : ℕ) :
    ext typ (fun J J' => (L.map (fun a => f a J J')).sum) s so = (L.map (fun a => ext typ (f a) s so)).sum := by
  induction L with
  | nil =>
    have := ext_smul typ (fun _ _ => 0) 0 s so
    simp only [zero_mul] at this; simpa using this
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ext_add typ (f a) (fun J J' => (L.map (fun a => f a J J')).sum), ih]

include ht in
theorem sel_letter (sel : List (Sp (HP n c) × ℕ)) (hl : sel.length ≤ 4) (s so : ℕ) (hs : s ∈ insOf typ) :
    ext typ (sq typ hpos kap W sel unit) s so = rLetter typ (sel.map sy) false (slotV W (slotsOf sel) kap) s so := by
  rw [rLetter_tensor typ _ _ s so hs (choices_ok typ _)]
  have h1 : slotV W (slotsOf sel) kap 1 = W := by simp [slotV]
  rw [h1]
  have h2 : ((choices typ (sel.map sy) false).map (fun ch => W ^ fcs (ch.map (rc (slotV W (slotsOf sel) kap))) *
      ext typ (tens (ch.map (rc (slotV W (slotsOf sel) kap))) unit) s so)) =
      ((choices typ (sel.map sy) false).map (List.map (rc (slotV W (slotsOf sel) kap)))).map
        (fun cs => W ^ fcs cs * ext typ (tens cs unit) s so) := by rw [List.map_map]; rfl
  rw [h2, choices_sel typ ht W kap sel hl]
  rw [ext_congr typ _ (cht W ((prodL (sel.map (chs typ hpos kap))).map List.flatten) unit)
    (fun J _ J' _ => sq_choices typ hpos kap W sel unit J J')]
  unfold cht
  rw [ext_lsum typ _ (fun cs J J' => W ^ fcs cs * tens cs unit J J')]
  congr 1; apply List.map_congr_left; intro cs _; exact ext_smul typ _ _ s so

/-! ### the selections -/

theorem sels_ok (Qs : List (Sp (HP n c))) (hk : ∀ q ∈ Qs, q.1 ∈ kindsOf typ) : ∀ sel ∈ sels Qs, selOK typ sel := by
  induction Qs with
  | nil => intro sel h; simp [sels] at h; subst h; intro q hq; simp at hq
  | cons q qs ih =>
    have ih := ih (fun q' h => hk q' (List.mem_cons_of_mem _ h))
    have hq := hk q List.mem_cons_self
    intro sel h
    simp only [sels, List.mem_append, List.mem_map] at h
    rcases h with (h | ⟨l, hl, rfl⟩) | h
    · exact ih sel h
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨hq, Or.inl rfl⟩
      · exact ih l hl r hr
    · split_ifs at h with hc
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
        intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨hq, Or.inr ⟨rfl, hc⟩⟩
        · exact ih l hl r hr
      · simp at h
theorem selW_nonneg (Qs : List (Sp (HP n c))) (hw : ∀ q ∈ Qs, 0 ≤ q.2.2) : ∀ sel ∈ sels Qs, 0 ≤ selW sel := by
  induction Qs with
  | nil => intro sel h; simp [sels] at h; subst h; simp [selW]
  | cons q qs ih =>
    have ih := ih (fun q' h => hw q' (List.mem_cons_of_mem _ h))
    have hq := hw q List.mem_cons_self
    intro sel h
    simp only [sels, List.mem_append, List.mem_map] at h
    rcases h with (h | ⟨l, hl, rfl⟩) | h
    · exact ih sel h
    · simp only [selW, List.map_cons, List.prod_cons]; exact mul_nonneg (pow_nonneg hq _) (ih l hl)
    · split_ifs at h
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
        simp only [selW, List.map_cons, List.prod_cons]; exact mul_nonneg (pow_nonneg hq _) (ih l hl)
      · simp at h

theorem two_of_count {α γ : Type} [DecidableEq γ] (f : α → γ) (c : γ) : ∀ l : List α, 2 ≤ (l.map f).count c →
    ∃ a b r, l.Perm (a :: b :: r) ∧ f a = c ∧ f b = c := by
  have h1 : ∀ l : List α, 1 ≤ (l.map f).count c → ∃ a r, l.Perm (a :: r) ∧ f a = c := by
    intro l h
    obtain ⟨a, ha, e⟩ := List.mem_map.1 (List.count_pos_iff.1 h)
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    exact ⟨a, s ++ t, List.perm_middle, e⟩
  intro l h
  obtain ⟨a, r, hp, e⟩ := h1 l (by omega)
  have h2 : 1 ≤ (r.map f).count c := by
    have := (hp.map f).count_eq c
    rw [this, List.map_cons, e, List.count_cons_self] at h; omega
  obtain ⟨b, r', hp', e'⟩ := h1 r h2
  exact ⟨a, b, r', hp.trans (List.Perm.cons a hp'), e, e'⟩

theorem kinds_le (k : ℕ) (hk : k ∈ kindsOf typ) : k ≤ 6 := by
  unfold kindsOf at hk; split at hk <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;> omega

include ht in
/-- a selection is a letter or vanishes -/
theorem sel_cases (sel : List (Sp (HP n c) × ℕ)) (hs : selOK typ sel) :
    ∃ (d : ℝ) (vl : List (ℕ × ℕ)) (σ : ℕ → HP n c), 0 ≤ d ∧ vl ∈ monomials typ ∧ ∀ s ∈ insOf typ, ∀ so,
      ext typ (sq typ hpos kap W sel unit) s so = d * rLetter typ vl false (slotV W σ kap) s so := by
  have hnil : [] ∈ monomials typ := by interval_cases typ <;> decide +kernel
  have zero : EqM (sq typ hpos kap W sel unit) (fun _ _ => 0) → ∃ (d : ℝ) (vl : List (ℕ × ℕ)) (σ : ℕ → HP n c), 0 ≤ d ∧ vl ∈ monomials typ ∧
      ∀ s ∈ insOf typ, ∀ so, ext typ (sq typ hpos kap W sel unit) s so = d * rLetter typ vl false (slotV W σ kap) s so := by
    intro h
    refine ⟨0, [], fun _ => HP.o n c, le_rfl, hnil, fun s _ so => ?_⟩
    rw [ext_congr typ _ _ h, zero_mul]
    have := ext_smul typ (fun _ _ => 0) 0 s so
    simpa using this
  by_cases hbig : 4 < mult sel
  · exact zero (sq_big typ hpos kap W sel hs hbig)
  have hlen : sel.length ≤ mult sel := by
    clear zero hbig
    induction sel with
    | nil => simp [mult]
    | cons q sel ih =>
      have := ih (fun q' h => hs q' (List.mem_cons_of_mem _ h))
      have h1 := (hs q List.mem_cons_self).2
      simp only [mult, List.map_cons, List.sum_cons, List.length_cons] at this ⊢; omega
  have hword := List.all_eq_true.1 (words_ok typ ht sel.length (by omega)) (sel.map sy) (by
    have := mem_prodL_replicate (alph typ) (sel.map sy) (by
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      obtain ⟨h1, h2⟩ := hs q hq
      unfold alph
      refine List.mem_flatMap.2 ⟨q.1.1, h1, ?_⟩
      rcases h2 with h2 | ⟨h2, h3⟩
      · split_ifs <;> simp [sy, h2]
      · rw [ite_eq_left h3]; simp [sy, h2])
    simpa using this)
  have hm : ((sel.map sy).map (fun s => s.2)).sum = mult sel := by simp [mult, sy, Function.comp_def]
  simp only [hm, Bool.or_eq_true, decide_eq_true_eq, hbig, false_or] at hword
  rcases hword with hb | hgood
  · -- a repeated law
    apply zero
    obtain ⟨e, hc, hb⟩ := List.any_eq_true.1 hb
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    obtain ⟨a, b, r, hp, ea, eb⟩ := two_of_count sy e sel hb.2
    refine (sq_perm typ hpos kap W hp unit).trans ?_
    have ha := hs a (hp.mem_iff.2 List.mem_cons_self)
    have e1 : a.1.1 = e.1 := congrArg Prod.fst ea
    have e2 : a.2 = e.2 := congrArg Prod.snd ea
    have e3 : b.1.1 = e.1 := congrArg Prod.fst eb
    have e4 : b.2 = e.2 := congrArg Prod.snd eb
    refine sq_bad typ hpos kap W a b r (by rw [e1, e3]) (by rw [e2, e4]) (kinds_le typ _ ha.1) ?_ unit
    rcases ha.2 with h | ⟨h, h'⟩
    · left; refine ⟨?_, h⟩
      rcases hb.1 with h1 | h1
      · rw [e1]; exact h1
      · omega
    · exact Or.inr ⟨h', h⟩
  · -- a monomial
    let r : Sp (HP n c) × ℕ → Sp (HP n c) × ℕ → Prop := fun a b => key (sy a) ≤ key (sy b)
    let sel' := sel.insertionSort r
    have hp : sel'.Perm sel := List.perm_insertionSort r sel
    have hmap : sel'.map sy = srt (sel.map sy) :=
      List.map_insertionSort r (fun a b => key a ≤ key b) sy sel (fun a _ b _ => Iff.rfl)
    refine ⟨1, sel'.map sy, slotsOf sel', zero_le_one, by rw [hmap]; simpa using hgood, fun s hs' so => ?_⟩
    rw [one_mul, ← sel_letter typ ht W kap sel' (by rw [hp.length_eq]; omega) s so hs']
    exact ext_congr typ _ _ (sq_perm typ hpos kap W hp.symm unit) s so

include ht in
/-- **the transfer of a tier matrix is a nonnegative combination of local letters at the positions of the tier** -/
theorem tier_cone (Qs : List (Sp (HP n c))) (hk : ∀ q ∈ Qs, q.1 ∈ kindsOf typ) (hw : ∀ q ∈ Qs, 0 ≤ q.2.2) :
    ∃ L : List (ℝ × List (ℕ × ℕ) × (ℕ → HP n c)), (∀ r ∈ L, 0 ≤ r.1 ∧ r.2.1 ∈ monomials typ) ∧ ∀ s ∈ insOf typ, ∀ so,
      ext typ (mn (spA typ hpos kap W Qs)) s so =
        (L.map (fun r => r.1 * rLetter typ r.2.1 false (slotV W r.2.2 kap) s so)).sum := by
  have h1 := mn_expand typ hpos kap W Qs (fun q hq => kinds_le typ _ (hk q hq))
  have key : ∀ S : List (List (Sp (HP n c) × ℕ)), (∀ sel ∈ S, selOK typ sel ∧ 0 ≤ selW sel) →
      ∃ L : List (ℝ × List (ℕ × ℕ) × (ℕ → HP n c)), (∀ r ∈ L, 0 ≤ r.1 ∧ r.2.1 ∈ monomials typ) ∧ ∀ s ∈ insOf typ, ∀ so,
        (S.map (fun sel => ext typ (fun J J' => selW sel * sq typ hpos kap W sel unit J J') s so)).sum =
          (L.map (fun r => r.1 * rLetter typ r.2.1 false (slotV W r.2.2 kap) s so)).sum := by
    intro S
    induction S with
    | nil => intro _; exact ⟨[], by simp, by simp⟩
    | cons sel S ih =>
      intro h
      obtain ⟨L, hL, hE⟩ := ih (fun sel' h' => h sel' (List.mem_cons_of_mem _ h'))
      obtain ⟨h2, h3⟩ := h sel List.mem_cons_self
      obtain ⟨d, vl, σ, hc, hvl, he⟩ := sel_cases typ ht W kap sel h2
      refine ⟨(selW sel * d, vl, σ) :: L, ?_, fun s hs so => ?_⟩
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨mul_nonneg h3 hc, hvl⟩
        · exact hL r hr
      · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hE s hs so, ext_smul typ (sq typ hpos kap W sel unit) (selW sel) s so,
          he s hs so]
        ring
  obtain ⟨L, hL, hE⟩ := key (sels Qs) (fun sel h => ⟨sels_ok typ Qs hk sel h, selW_nonneg Qs hw sel h⟩)
  refine ⟨L, hL, fun s hs so => ?_⟩
  rw [ext_congr typ _ _ h1, ext_lsum typ _ (fun sel J J' => selW sel * sq typ hpos kap W sel unit J J'), hE s hs so]
end

end EL.Mn
