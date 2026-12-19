/-
  Phase 12 (vertex classes, semantics 5): h_{m+1}(d) ≤ s_f on a key from a certified entry (`key_bound`).
  The three kinds of stops of the chain decomposition: τ = m + 1 (`stopL2`), τ = 0 (`stop0`), 1 ≤ τ ≤ m (`stopTau`).
-/
import EnzymeLoadingLean.VxSem4

namespace EL.Vx
open EL EL.Path EL.Chain EL.S64 EL.Support EL.Letters EL.LGen EL.TailCov EL.Tails EL.KPCov Finset

theorem mkI_eval (sf s1p s2p : List (Int × Nat)) (g1 g2 big : Bool) (q : Rg) (G : List Expr)
    (C : Expr × Expr → Expr) (X : List Expr) (x : ℕ → ℝ) :
    (mkI sf s1p s2p g1 g2 big q G C X).1.eval x =
      (kz sf q.b q.c (q.z - 1)).eval x - (C (absd q s1p s2p g1 g2)).eval x := by
  simp [mkI]

theorem mkI_gens (sf s1p s2p : List (Int × Nat)) (g1 g2 big : Bool) (q : Rg) (G : List Expr)
    (C : Expr × Expr → Expr) (X : List Expr) (x : ℕ → ℝ) (hG : ∀ g ∈ G, 0 ≤ g.eval x) (hX : ∀ g ∈ X, 0 ≤ g.eval x)
    (A1 A2 : ℝ)
    (e1 : (absd q s1p s2p g1 g2).1.eval x = A1) (e2 : (absd q s1p s2p g1 g2).2.eval x = A2)
    (h1 : 0 ≤ A1) (h2 : 0 ≤ A2) (h3 : 0 ≤ (if big then A2 else A1) - (if big then A1 else A2)) :
    ∀ g ∈ (mkI sf s1p s2p g1 g2 big q G C X).2, 0 ≤ g.eval x := by
  intro g hg
  simp only [mkI, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (hg | rfl | rfl | rfl) | hg
  · exact hG g hg
  · rw [e1]; exact h1
  · rw [e2]; exact h2
  · cases big <;> simp only [Bool.false_eq_true, ite_true, ite_false, Expr.eval_sub', e1, e2] at h3 ⊢ <;> exact h3
  · exact hX g hg

theorem xU_S0 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (hm1 : 1 ≤ m) (W : ℝ) :
    ∀ g ∈ [rgU.S0 - 1], 0 ≤ g.eval (xU n m W) := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  have h := EL.ULowDom.Xq_one n hn m hm1
  obtain ⟨hP, hX, -⟩ := cut_m_vals n m
  simp [rgU, xU]; linarith

theorem todd_eq (m : ℕ) : (!decide (Odd (m + 1))) = decide (Odd m) := by
  rcases Nat.even_or_odd m with h | h
  · simp [Nat.not_odd_iff_even.2 h, h.add_one]
  · simp [h, Nat.not_odd_iff_even.2 h.add_one]

theorem noncarrier_ne (i : Fin 37) (h : isCarrier i = false) : i.val ≠ 6 ∧ i.val ≠ 7 := by
  revert i h; decide

theorem E_zero (n : ℕ → ℝ) (m : ℕ) :
    Lam n 0 m = Pim n m ∧ E1 n 0 m = (if Odd m then S0r n m else S1r n m) ∧
      E2 n 0 m = (if Odd m then S1r n m else S0r n m) := by
  refine ⟨rfl, ?_, ?_⟩ <;> by_cases h : Odd m <;> simp [E1, E2, h, S0r, S1r]

theorem flip_par (m : ℕ) (g : Bool) : (if (m + 1) % 2 = 0 then g else !g) = (if decide (Odd m) then g else !g) := by
  rcases Nat.even_or_odd m with h | h
  · have : (m + 1) % 2 ≠ 0 := by obtain ⟨k, rfl⟩ := h; omega
    simp [this, Nat.not_odd_iff_even.2 h]
  · have : (m + 1) % 2 = 0 := by obtain ⟨k, rfl⟩ := h; omega
    simp [this, h]

theorem flip_tau (m τ : ℕ) (h : τ ≤ m + 1) (g : Bool) :
    (if (m + 1 - τ) % 2 = 0 then g else !g) = (if decide (Odd τ) == decide (Odd m) then !g else g) := by
  rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd τ with ht | ht
  · have : (m + 1 - τ) % 2 ≠ 0 := by obtain ⟨a, rfl⟩ := hm; obtain ⟨b, rfl⟩ := ht; omega
    simp [this, Nat.not_odd_iff_even.2 hm, Nat.not_odd_iff_even.2 ht]
  · have : (m + 1 - τ) % 2 = 0 := by obtain ⟨a, rfl⟩ := hm; obtain ⟨b, rfl⟩ := ht; omega
    simp [this, Nat.not_odd_iff_even.2 hm, ht]
  · have : (m + 1 - τ) % 2 = 0 := by obtain ⟨a, rfl⟩ := hm; obtain ⟨b, rfl⟩ := ht; omega
    simp [this, hm, Nat.not_odd_iff_even.2 ht]
  · have : (m + 1 - τ) % 2 ≠ 0 := by obtain ⟨a, rfl⟩ := hm; obtain ⟨b, rfl⟩ := ht; omega
    simp [this, hm, ht]

theorem par_pred (τ : ℕ) (h : 1 ≤ τ) : (!decide (Odd (τ - 1))) = decide (Odd τ) := by
  obtain ⟨k, rfl⟩ : ∃ k, τ = k + 1 := ⟨τ - 1, by omega⟩
  rw [Nat.add_sub_cancel]; exact todd_eq k |>.symm ▸ by
    rcases Nat.even_or_odd k with h | h
    · simp [Nat.not_odd_iff_even.2 h, h.add_one]
    · simp [h, Nat.not_odd_iff_even.2 h.add_one]

theorem div_bound (P V rest f : ℝ) (hP : 0 < P) (h : P * V + rest ≤ f) : V ≤ (f - rest) / P := by
  rw [le_div_iff₀ hP]; linarith

theorem letH0R_dom (i : Fin 37) (nv n0 : ℝ) (hnv : 1 ≤ nv) (hn0 : 1 ≤ n0) (e1 e2 : Bool) (A1 A2 : ℝ) (h1 : 0 ≤ A1)
    (h2 : 0 ≤ A2) (k k' : ℕ)
    (hd : pdom (if gpos (L i) then e1 else !e1) (if gpos (L i) then e2 else !e2) k k' = true) :
    letH0R (L i) nv n0 e1 e2 A1 A2 k ≤ letH0R (L i) nv n0 e1 e2 A1 A2 k' := by
  have hl : gsignOK (L i) = true := by
    have := List.all_eq_true.1 gsign_all i.val (List.mem_range.2 i.isLt); rwa [letOf_L] at this
  unfold letH0R
  by_cases hz : (L i).gc = 0 ∧ (L i).gn = 0
  · simp only [if_pos hz, le_refl]
  · simp only [if_neg hz]
    obtain ⟨hp, hneg⟩ := gsign_sem (L i) hl nv hnv hz
    have hg0 : 0 ≤ sgnR (gpos (L i)) (((L i).gc : ℝ) + (L i).gn * nv) := by
      cases hg : gpos (L i)
      · have := hneg hg; simp only [sgnR, Bool.false_eq_true, ite_false]; unfold gR at this; linarith
      · have := hp hg; simp only [sgnR, ite_true]; unfold gR at this; linarith
    have := ip_pt_dom _ _ A1 A2 n0 h1 h2 hn0 k k' hd
    have := mul_le_mul_of_nonneg_left this hg0
    linarith

/-- the slice of the stop tier τ -/
def slOf (m τ : ℕ) : ℕ := if (!decide (Odd m) && decide (Odd τ)) = true then (if τ = 1 then 1 else 3) else 0

theorem slOf_ok (m τ : ℕ) (h1 : 1 ≤ τ) (h2 : τ ≤ m) :
    SliceOK τ m (slOf m τ) ∧ slOf m τ ∈ needSl (decide (Odd m)) (decide (Odd τ)) ∧ (slOf m τ = 1 → Even m) := by
  unfold slOf
  by_cases hc : (!decide (Odd m) && decide (Odd τ)) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hc
    obtain ⟨hm, ht⟩ := hc
    have hme := Nat.not_odd_iff_even.1 hm
    have hlt : τ < m := by
      rcases Nat.lt_or_eq_of_le h2 with h | h
      · exact h
      · subst h; exact absurd ht hm
    have hc' : (!decide (Odd m) && decide (Odd τ)) = true := by simp [hm, ht]
    rw [if_pos hc']
    by_cases h1' : τ = 1
    · rw [if_pos h1']
      refine ⟨⟨h1, h2, Or.inr (Or.inl ⟨rfl, h1', hlt⟩)⟩, by simp [needSl, hm, ht], fun _ => hme⟩
    · rw [if_neg h1']
      have h3 : 3 ≤ τ := by obtain ⟨k, rfl⟩ := ht; omega
      refine ⟨⟨h1, h2, Or.inr (Or.inr ⟨rfl, h3, ht, hlt⟩)⟩, by simp [needSl, hm, ht], fun h => by omega⟩
  · rw [if_neg hc]
    refine ⟨⟨h1, h2, Or.inl rfl⟩, ?_, fun h => by omega⟩
    simp only [needSl]; rw [if_neg hc]; simp

/-- the bound of a stop on τ ≥ 1 evaluated -/
theorem Ctau_eval (q : Rg) (r : RD) (g1 : Bool) (term : Expr) (ad : Expr × Expr) (x : ℕ → ℝ) :
    (Ctau q r g1 term ad).eval x = (q.a.eval x + 1) * (r.Lam.eval x * term.eval x + r.E1.eval x *
      (if g1 then ad.1.eval x else ad.2.eval x) + r.E2.eval x * (if g1 then ad.2.eval x else ad.1.eval x)) +
      q.a.eval x * (if g1 then ad.2.eval x else ad.1.eval x) := by
  cases g1 <;> simp [Ctau, PnE, PqE]

section stops

variable (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (hm1 : 1 ≤ m) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
  (sf s1p s2p : List (Int × Nat)) (hf : PG S3 14 sf) (h1p : PG S3 14 s1p) (h2p : PG S3 14 s2p)
  (g1 g2 big : Bool) (es : List Entry)
  (hE : entryOK sf s1p s2p (decide (Odd (m + 1)), g1, g2, big) es = true)
  (hg1 : g1 = decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s1p))
  (hg2 : g2 = decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p))
  (hbig : big = decide (|-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p| ≤ |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|))

include hn hm1 hW hf h1p h2p hE hg1 hg2 hbig

/-- shared: the entry's parts, the moduli and the item certificate on any region point with the path values -/
theorem entry_parts :
    g1 ≠ g2 ∧ coverOK (decide (Odd (m + 1)), g1, g2, big) es = true ∧
      ∀ e ∈ es, itemOK sf s1p s2p (decide (Odd (m + 1)), g1, g2, big) e.1 e.2.1 e.2.2 = true := by
  simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hE
  exact ⟨hE.1.1, hE.1.2, hE.2⟩

theorem big_nonneg :
    0 ≤ (if big then |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p| else |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|) -
      (if big then |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p| else |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|) := by
  have key : ∀ A1 A2 : ℝ, 0 ≤ (if decide (A1 ≤ A2) then A2 else A1) - (if decide (A1 ≤ A2) then A1 else A2) := by
    intro A1 A2; by_cases h : A1 ≤ A2
    · simp only [decide_eq_true h, ite_true]; linarith
    · simp only [decide_eq_false h, Bool.false_eq_true, ite_false]; linarith [not_le.1 h]
  rw [hbig]; exact key _ _

/-- the certified inequality of an item at a region point (fields = path values), as f − C ≥ 0 -/
theorem item_at (e : Entry) (he : e ∈ es) (q : Rg) (G : List Expr) (C : Expr × Expr → Expr) (X : List Expr)
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (hq : q.ev x = pathR n m W) (hG : ∀ g ∈ G, 0 ≤ g.eval x)
    (hX : ∀ g ∈ X, 0 ≤ g.eval x)
    (hshape : ineq sf s1p s2p (decide (Odd (m + 1)), g1, g2, big) e.1 = mkI sf s1p s2p g1 g2 big q G C X) :
    (C (absd q s1p s2p g1 g2)).eval x ≤ kEval (tv (n (m + 2)) (n (m + 3)) W) sf := by
  obtain ⟨-, -, hall⟩ := entry_parts n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
  obtain ⟨ea1, ea2⟩ := ad_eval n m W q x hq s1p s2p h1p h2p g1 g2 hg1 hg2
  have hgs := mkI_gens sf s1p s2p g1 g2 big q G C X x hG hX _ _ ea1 ea2 (abs_nonneg _) (abs_nonneg _)
    (big_nonneg n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig)
  rw [← hshape] at hgs
  have := itemOK_sound sf s1p s2p _ e.1 e.2.1 e.2.2 (hall e he) x hx hgs
  rw [hshape, mkI_eval] at this
  have eb : q.b.eval x = n (m + 2) := by have := congrArg RgR.b hq; simpa [Rg.ev, pathR] using this
  have ec : q.c.eval x = n (m + 3) := by have := congrArg RgR.c hq; simpa [Rg.ev, pathR] using this
  have ez : q.z.eval x = W + 1 := by have := congrArg RgR.z hq; simpa [Rg.ev, pathR] using this
  rw [kz_eval x q.b q.c q.z _ _ W eb ec ez sf hf] at this
  linarith

/-- the region point of the stop on L − 2: its letter bound in path terms -/
theorem letB_path (q : Rg) (x : ℕ → ℝ) (hq : q.ev x = pathR n m W) (j : Fin 37) (pe : Bool) :
    (letB (letOf j.val) q.a g1 g2 (absd q s1p s2p g1 g2) big q.Xp (2 * q.Pp - 1 - q.Xp) pe).eval x =
      letBR (L j) (n (m + 1)) g1 g2 |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|
        |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p| big (XT n m) (ZT n m) pe := by
  obtain ⟨ea1, ea2⟩ := ad_eval n m W q x hq s1p s2p h1p h2p g1 g2 hg1 hg2
  obtain ⟨hP, hX, hZ⟩ := cut_m_vals n m
  have ea : q.a.eval x = n (m + 1) := by have := congrArg RgR.a hq; simpa [Rg.ev, pathR] using this
  have eXp : q.Xp.eval x = XT n m := by rw [ev_Xp, hq, hX]; simp [RgR.Xp, RgR.Pp, pathR]
  have ePp : q.Pp.eval x = PiT n m := by rw [ev_Pp, hq, hP]; simp [RgR.Pp, pathR]
  rw [eval_letB, letOf_L, ea, ea1, ea2]
  simp only [Expr.eval_sub', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_ofNat, Nat.cast_one, eXp, ePp]
  rw [show ZT n m = 2 * PiT n m - 1 - XT n m by linarith [XZ_sum n m]]

/-- **the stop on L − 2** (τ = m + 1): NC_m(d) ≤ s_f -/
theorem stopL2 :
    NC n m (sgnR g1 |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|, sgnR g2 |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|) ≤
      kEval (tv (n (m + 2)) (n (m + 3)) W) sf := by
  obtain ⟨hne, hcov, -⟩ := entry_parts n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
  have hlc : letCover es 0 false 0 g1 g2 = true := by
    simp only [coverOK, Bool.and_eq_true] at hcov; exact hcov.1.1
  unfold NC; apply Finset.sup'_le; intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨h6, h7⟩ := noncarrier_ne i hi
  have hc := List.all_eq_true.1 hlc i.val (List.mem_range.2 i.isLt)
  simp only [Bool.or_eq_true, beq_iff_eq, h6, h7, false_or, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨e, he, ⟨⟨⟨⟨hk, -⟩, -⟩, hj⟩, hd⟩⟩ := hc
  set j : Fin 37 := ⟨e.1.li, hj⟩
  have hb := big_nonneg n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
  have k1 := K_dom n hn m i j g1 g2 |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|
    |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p| (abs_nonneg _) (abs_nonneg _) hd
  have k2 := K_le_letB n hn m j g1 g2 hne |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|
    |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p| (abs_nonneg _) (abs_nonneg _) big hb
  refine le_trans k1 (le_trans k2 ?_)
  rcases Nat.even_or_odd m with hme | hmo
  · -- even T: the slice τ = 1
    have hpar : decide (Odd (m + 1)) = true := by simp [hme.add_one]
    have hdm : decide (Odd m) = false := by simp [Nat.not_odd_iff_even.2 hme]
    have hs : SliceOK 1 m 1 := ⟨le_rfl, hm1, Or.inr (Or.inl ⟨rfl, rfl, by obtain ⟨k, rfl⟩ := hme; omega⟩)⟩
    have hq := rgD_ev n m W 1 1 hs
    rw [hdm, show decide (Odd 1) = true by decide] at hq
    have hG := gD_nonneg n hn m W hW 1 1 hs (fun _ => hme)
    rw [hdm, show decide (Odd 1) = true by decide] at hG
    have hshape : ineq sf s1p s2p (decide (Odd (m + 1)), g1, g2, big) e.1 =
        mkI sf s1p s2p g1 g2 big (rgD (rdOf 1) false true) (gD 1 false true)
          (fun ad => letB (letOf e.1.li) (rgD (rdOf 1) false true).a g1 g2 ad big (rgD (rdOf 1) false true).Xp
            (2 * (rgD (rdOf 1) false true).Pp - 1 - (rgD (rdOf 1) false true).Xp) true) := by
      rw [hpar]; simp [ineq, hk]
    have := item_at n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig e he _ _ _ _ _
      (xD_nonneg n hn m W hW 1 1 hs) hq hG (by simp) hshape
    rw [letB_path n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig _ _ hq j true] at this
    rw [hdm]; exact this
  · -- odd T: region U
    have hpar : decide (Odd (m + 1)) = false := by simp [Nat.not_odd_iff_even.2 hmo.add_one]
    have hdm : decide (Odd m) = true := by simp [hmo]
    have hq := rgU_ev n m W
    have hG := cutG_nonneg n hn m W hW rgU (xU n m W) hq
    rw [hdm] at hG
    have hshape : ineq sf s1p s2p (decide (Odd (m + 1)), g1, g2, big) e.1 =
        mkI sf s1p s2p g1 g2 big rgU (rgU.cutG true)
          (fun ad => letB (letOf e.1.li) rgU.a g1 g2 ad big rgU.Xp (2 * rgU.Pp - 1 - rgU.Xp) false) [rgU.S0 - 1] := by
      rw [hpar]; simp [ineq, hk]
    have := item_at n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig e he _ _ _ _ _
      (xU_nonneg n hn m W hW) hq hG (xU_S0 n hn m hm1 W) hshape
    rw [letB_path n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig _ _ hq j false] at this
    rw [hdm]; exact this

/-- **the stop on 0** -/
theorem stop0 :
    Cst n 0 (m + 1) (sgnR g1 |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|,
      sgnR g2 |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|) ≤ kEval (tv (n (m + 2)) (n (m + 3)) W) sf := by
  obtain ⟨hne, hcov, -⟩ := entry_parts n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
  set A1 := |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|
  set A2 := |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|
  set f := kEval (tv (n (m + 2)) (n (m + 3)) W) sf
  set todd := decide (Odd m)
  set e1 := if todd then g1 else !g1
  set e2 := if todd then g2 else !g2
  have hpc : ptCover es e1 e2 = true := by
    simp only [coverOK, Bool.and_eq_true, todd_eq] at hcov; exact hcov.1.2
  rw [Cst_closed n 0 (m + 1) _ (Nat.zero_le _), Cst_self, if_pos rfl, seg_cut n 0 m (Nat.zero_le _),
    flip_sgn, Nat.sub_zero, flip_par, flip_par]
  obtain ⟨hneg, hpos⟩ := neg_pos_parts g1 g2 hne A1 A2 (abs_nonneg _) (abs_nonneg _)
  rw [hneg, hpos]
  obtain ⟨eL, eE1, eE2⟩ := E_zero n m
  rw [eL, eE1, eE2]
  set Pn := if g1 then A2 else A1
  set Pq := if g1 then A1 else A2
  set a := n (m + 1)
  set Λ := Pim n m
  set Sp := if Odd m then S0r n m else S1r n m
  set So := if Odd m then S1r n m else S0r n m
  set rest := Pn * (a + (a + 1) * So) + Pq * ((a + 1) * Sp)
  have hΛ : 0 < (a + 1) * Λ := by
    have := S01_nonneg n hn m; have := hn (m + 1)
    have : 0 < Λ := by simp only [Λ]; rw [Pim_eq]; linarith
    positivity
  -- every point of H₀
  have hpt : ∀ k < 9, (a + 1) * Λ * ip (sgnR e1 A1, sgnR e2 A2) (ptR k (n 0)) + rest ≤ f := by
    intro k hk
    have hc := List.all_eq_true.1 hpc k (List.mem_range.2 hk)
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨e, he, hk1, hd⟩ := hc
    have hdom := ip_pt_dom e1 e2 A1 A2 (n 0) (abs_nonneg _) (abs_nonneg _) (hn 0) k e.1.pt hd
    have hq := rgU_ev n m W
    have hG := cutG_nonneg n hn m W hW rgU (xU n m W) hq
    have hshape : ineq sf s1p s2p (decide (Odd (m + 1)), g1, g2, big) e.1 =
        mkI sf s1p s2p g1 g2 big rgU (rgU.cutG todd)
          (fun ad => C0 rgU todd g1 (h0v e.1.pt rgU.n0 e1 e2 ad) ad) [rgU.S0 - 1] := by
      have h0 : e.1.kind ≠ 0 := by omega
      simp [ineq, h0, hk1, todd_eq, todd, e1, e2]
    have hc := item_at n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig e he _ _ _ _ _
      (xU_nonneg n hn m W hW) hq hG (xU_S0 n hn m hm1 W) hshape
    obtain ⟨ea1, ea2⟩ := ad_eval n m W rgU (xU n m W) hq s1p s2p h1p h2p g1 g2 hg1 hg2
    have en0 : rgU.n0.eval (xU n m W) = n 0 := by have := congrArg RgR.n0 hq; simpa [Rg.ev, pathR] using this
    have ea : rgU.a.eval (xU n m W) = a := by have := congrArg RgR.a hq; simpa [Rg.ev, pathR] using this
    have eS0 : rgU.S0.eval (xU n m W) = S0r n m := by simp [rgU, xU]
    have eS1 : rgU.S1.eval (xU n m W) = S1r n m := by simp [rgU, xU]
    simp only [C0, PnE, PqE, Rg.Spar, Rg.Soth, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one,
      eval_h0v, ea1, ea2, en0, ea, eS0, eS1] at hc
    have hPim : 1 + S0r n m + S1r n m = Λ := (Pim_eq n m).symm
    have hif : ∀ (b : Bool) (u v : Expr), (if b then u else v).eval (xU n m W) = if b then u.eval (xU n m W) else
        v.eval (xU n m W) := by intro b u v; cases b <;> rfl
    simp only [hif, ea1, ea2, eS0, eS1] at hc
    have hSp : (if todd then S0r n m else S1r n m) = Sp := by by_cases h : Odd m <;> simp [todd, Sp, h]
    have hSo : (if todd then S1r n m else S0r n m) = So := by by_cases h : Odd m <;> simp [todd, So, h]
    have hPn : (if g1 then A2 else A1) = Pn := rfl
    have hPq : (if g1 then A1 else A2) = Pq := rfl
    rw [hPim, hSp, hSo, hPn, hPq] at hc
    have := mul_le_mul_of_nonneg_left hdom (le_of_lt hΛ)
    have hexp : (a + 1) * (Λ * ip (sgnR e1 A1, sgnR e2 A2) (ptR e.1.pt (n 0)) + Sp * Pq + So * Pn) + a * Pn =
        (a + 1) * Λ * ip (sgnR e1 A1, sgnR e2 A2) (ptR e.1.pt (n 0)) + rest := by simp only [rest]; ring
    linarith
  have hh : hT n 0 (sgnR e1 A1, sgnR e2 A2) ≤ (f - rest) / ((a + 1) * Λ) := by
    unfold hT; apply h_le; intro p hp
    obtain ⟨k, hk, rfl⟩ := H0_pts (n 0) p hp
    rw [le_div_iff₀ hΛ]; have := hpt k hk; linarith
  have := mul_le_mul_of_nonneg_left hh (le_of_lt hΛ)
  rw [mul_div_cancel₀ _ (ne_of_gt hΛ)] at this
  have hexp : (a + 1) * Λ * hT n 0 (sgnR e1 A1, sgnR e2 A2) + Pn * (a + (a + 1) * So) + Pq * ((a + 1) * Sp) =
      (a + 1) * Λ * hT n 0 (sgnR e1 A1, sgnR e2 A2) + rest := by simp only [rest]; ring
  linarith

/-- **the stops on 1 ≤ τ ≤ m** -/
theorem stopTau (τ : ℕ) (h1 : 1 ≤ τ) (h2 : τ ≤ m) :
    Cst n τ (m + 1) (sgnR g1 |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|,
      sgnR g2 |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|) ≤ kEval (tv (n (m + 2)) (n (m + 3)) W) sf := by
  obtain ⟨hne, hcov, -⟩ := entry_parts n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
  set A1 := |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|
  set A2 := |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|
  set f := kEval (tv (n (m + 2)) (n (m + 3)) W) sf
  set todd := decide (Odd m)
  set tauodd := decide (Odd τ)
  set e1 := if tauodd == todd then !g1 else g1
  set e2 := if tauodd == todd then !g2 else g2
  set sl := slOf m τ
  obtain ⟨hs, hmem, hsle⟩ := slOf_ok m τ h1 h2
  have hcv : letCover es 2 tauodd sl e1 e2 = true ∧ (sl = 1 → h0Cover es tauodd e1 e2 = true) := by
    simp only [coverOK, Bool.and_eq_true, todd_eq, List.all_eq_true] at hcov
    have := hcov.2 tauodd (by cases tauodd <;> simp) sl hmem
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    exact ⟨this.1, fun h => this.2.resolve_left (fun h' => h' h)⟩
  rw [Cst_closed n τ (m + 1) _ (by omega), Cst_self, if_neg (by omega), seg_cut n τ m h2, flip_sgn,
    flip_tau m τ (by omega), flip_tau m τ (by omega)]
  obtain ⟨hneg, hpos⟩ := neg_pos_parts g1 g2 hne A1 A2 (abs_nonneg _) (abs_nonneg _)
  rw [hneg, hpos]
  set Pn := if g1 then A2 else A1
  set Pq := if g1 then A1 else A2
  set a := n (m + 1)
  set Λ := Lam n τ m
  set rest := Pn * (a + (a + 1) * E2 n τ m) + Pq * ((a + 1) * E1 n τ m)
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hP : 0 < (a + 1) * Λ := by
    have := prI_ge_one n h0 (τ + 1) (m + 1); have := hn (m + 1)
    have : 0 < Λ := by simp only [Λ, Lam]; linarith
    positivity
  -- the region point of the stop tier
  have hq : (rgD (rdOf sl) todd tauodd).ev (xD n m W τ sl) = pathR n m W := rgD_ev n m W τ sl hs
  have hG := gD_nonneg n hn m W hW τ sl hs hsle
  obtain ⟨eR0, eR1, eE1, eE2⟩ := rdOf_ev n m W τ sl hs
  obtain ⟨ea1, ea2⟩ := ad_eval n m W (rgD (rdOf sl) todd tauodd) (xD n m W τ sl) hq s1p s2p h1p h2p g1 g2 hg1 hg2
  replace ea1 : (absd (rgD (rdOf sl) todd tauodd) s1p s2p g1 g2).1.eval (xD n m W τ sl) = A1 := ea1
  replace ea2 : (absd (rgD (rdOf sl) todd tauodd) s1p s2p g1 g2).2.eval (xD n m W τ sl) = A2 := ea2
  set x := xD n m W τ sl
  set r := rdOf sl
  set q := rgD r todd tauodd
  have eNu : nuD.eval x = n τ := by simp [x, nuD, xD]
  have eN0 : n0D.eval x = n 0 := by simp [x, n0D, xD]
  have ea : q.a.eval x = a := by have := congrArg RgR.a hq; simpa [Rg.ev, pathR] using this
  have eL : r.Lam.eval x = Λ := by
    simp only [RD.Lam, Expr.eval_add', Expr.eval_ofNat, Nat.cast_one, eE1, eE2, Λ, Lam_eq n τ m h2]
  obtain ⟨hPt, hXt⟩ := cut_tau n τ h1
  have eX : r.Xm1.eval x = XT n (τ - 1) := by
    simp only [RD.Xm1, RD.Pim1, RD.Ppre, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one, eR0, eR1, eN0,
      hXt, Ppre_eq n τ h1]
  have eP : r.Pim1.eval x = PiT n (τ - 1) := by
    simp only [RD.Pim1, RD.Ppre, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one, eR0, eR1, eN0, hPt,
      Ppre_eq n τ h1]
  have hZt : ZT n (τ - 1) = 2 * PiT n (τ - 1) - 1 - XT n (τ - 1) := by linarith [XZ_sum n (τ - 1)]
  -- the certified items of the stop
  have hitem : ∀ e ∈ es, e.1.kind = 2 → e.1.tauodd = tauodd → e.1.sl = sl →
      (a + 1) * Λ * (if sl = 1 then letH0R (letOf e.1.li) (n τ) (n 0) e1 e2 A1 A2 e.1.pt
        else letBR (letOf e.1.li) (n τ) e1 e2 A1 A2 big (XT n (τ - 1)) (ZT n (τ - 1)) tauodd) + rest ≤ f := by
    intro e he hk ht hsl
    have hshape : ineq sf s1p s2p (decide (Odd (m + 1)), g1, g2, big) e.1 =
        mkI sf s1p s2p g1 g2 big q (gD sl todd tauodd) (fun ad => Ctau q r g1
          (if sl = 1 then letH0 (letOf e.1.li) nuD n0D e1 e2 ad e.1.pt
           else letB (letOf e.1.li) nuD e1 e2 ad big r.Xm1 (2 * r.Pim1 - 1 - r.Xm1) tauodd) ad) := by
      have hk0 : e.1.kind ≠ 0 := by omega
      have hk1 : e.1.kind ≠ 1 := by omega
      simp only [ineq, hk0, hk1, if_false, todd_eq, ht, hsl]; rfl
    have hc := item_at n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig e he _ _ _ _ _
      (xD_nonneg n hn m W hW τ sl hs) hq hG (by simp) hshape
    rw [Ctau_eval, ea, eL, eE1, eE2, ea1, ea2] at hc
    have hterm : (if sl = 1 then letH0 (letOf e.1.li) nuD n0D e1 e2 (absd q s1p s2p g1 g2) e.1.pt
        else letB (letOf e.1.li) nuD e1 e2 (absd q s1p s2p g1 g2) big r.Xm1 (2 * r.Pim1 - 1 - r.Xm1) tauodd).eval x =
        (if sl = 1 then letH0R (letOf e.1.li) (n τ) (n 0) e1 e2 A1 A2 e.1.pt
         else letBR (letOf e.1.li) (n τ) e1 e2 A1 A2 big (XT n (τ - 1)) (ZT n (τ - 1)) tauodd) := by
      split_ifs
      · rw [eval_letH0, eNu, eN0, ea1, ea2]
      · rw [eval_letB, eNu, ea1, ea2, eX, hZt]
        simp only [Expr.eval_sub', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_ofNat, Nat.cast_one, eP, eX]
    rw [hterm] at hc
    have hexp : (a + 1) * (Λ * (if sl = 1 then letH0R (letOf e.1.li) (n τ) (n 0) e1 e2 A1 A2 e.1.pt
        else letBR (letOf e.1.li) (n τ) e1 e2 A1 A2 big (XT n (τ - 1)) (ZT n (τ - 1)) tauodd) +
        E1 n τ m * Pq + E2 n τ m * Pn) + a * Pn = (a + 1) * Λ * (if sl = 1 then
          letH0R (letOf e.1.li) (n τ) (n 0) e1 e2 A1 A2 e.1.pt
        else letBR (letOf e.1.li) (n τ) e1 e2 A1 A2 big (XT n (τ - 1)) (ZT n (τ - 1)) tauodd) + rest := by
      simp only [rest]; ring
    have hPn : (if g1 then A2 else A1) = Pn := rfl
    have hPq : (if g1 then A1 else A2) = Pq := rfl
    rw [hPn, hPq] at hc
    linarith
  -- every non-carrier letter of the stop tier
  have hNC : NC n (τ - 1) (sgnR e1 A1, sgnR e2 A2) ≤ (f - rest) / ((a + 1) * Λ) := by
    unfold NC; apply Finset.sup'_le; intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨h6, h7⟩ := noncarrier_ne i hi
    have hc := List.all_eq_true.1 hcv.1 i.val (List.mem_range.2 i.isLt)
    simp only [Bool.or_eq_true, beq_iff_eq, h6, h7, false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hc
    obtain ⟨e, he, ⟨⟨⟨⟨hk, ht⟩, hsl⟩, hj⟩, hd⟩⟩ := hc
    set j : Fin 37 := ⟨e.1.li, hj⟩
    have k1 := K_dom n hn (τ - 1) i j e1 e2 A1 A2 (abs_nonneg _) (abs_nonneg _) hd
    refine le_trans k1 ?_
    have hje : letOf e.1.li = L j := letOf_L j
    by_cases hs1 : sl = 1
    · -- the slice τ = 1: the exact h₀
      have hτ : τ = 1 := by
        obtain ⟨-, -, hs'⟩ := hs
        rcases hs' with h | ⟨-, h, -⟩ | ⟨h, -⟩ <;> first | omega | exact h
      have hτ0 : τ - 1 = 0 := by omega
      rw [hτ0]
      apply K_le_letH0 n hn j e1 e2 A1 A2
      intro k hk'
      apply div_bound _ _ _ _ hP
      have hcov0 := hcv.2 hs1
      have hcov1 := List.all_eq_true.1 hcov0 e he
      simp only [hk, ht, hsl, hs1, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcov1
      have hn1 : n τ = n 1 := by rw [hτ]
      rcases hcov1 with hz | hall
      · -- multiplier zero: the value does not depend on the point
        have := hitem e he hk ht hsl
        rw [if_pos hs1, hn1, hje] at this
        have heq : letH0R (L j) (n 1) (n 0) e1 e2 A1 A2 k = letH0R (L j) (n 1) (n 0) e1 e2 A1 A2 e.1.pt := by
          rw [← hje]; simp [letH0R, hz.1, hz.2]
        rw [heq]; linarith
      · have hk2 := List.all_eq_true.1 hall k (List.mem_range.2 hk')
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hk2
        obtain ⟨e', he', ⟨⟨⟨⟨hk', ht'⟩, hsl'⟩, hli⟩, hpd⟩⟩ := hk2
        have := hitem e' he' hk' ht' (hsl'.trans hs1.symm)
        rw [if_pos hs1, hn1, hli, hje] at this
        rw [hje] at hpd
        have hdom := letH0R_dom j (n 1) (n 0) (hn 1) (hn 0) e1 e2 A1 A2 (abs_nonneg _) (abs_nonneg _) k e'.1.pt hpd
        have := mul_le_mul_of_nonneg_left hdom (le_of_lt hP)
        linarith
    · have hb := big_nonneg n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
      have k2 := K_le_letB n hn (τ - 1) j e1 e2 (by simp only [e1, e2]; cases (tauodd == todd) <;> simpa) A1 A2
        (abs_nonneg _) (abs_nonneg _) big hb
      rw [show τ - 1 + 1 = τ by omega, par_pred τ h1] at k2
      refine le_trans k2 (div_bound _ _ _ _ hP ?_)
      have := hitem e he hk ht hsl
      rw [if_neg hs1, hje] at this
      exact this
  have := mul_le_mul_of_nonneg_left hNC (le_of_lt hP)
  rw [mul_div_cancel₀ _ (ne_of_gt hP)] at this
  have hexp : (a + 1) * Λ * NC n (τ - 1) (sgnR e1 A1, sgnR e2 A2) + Pn * (a + (a + 1) * E2 n τ m) +
      Pq * ((a + 1) * E1 n τ m) = (a + 1) * Λ * NC n (τ - 1) (sgnR e1 A1, sgnR e2 A2) + rest := by
    simp only [rest]; ring
  linarith

end stops

end EL.Vx
