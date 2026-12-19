/-
  Phase 13 (first family, step 2): the dead-word chain certificates and the bound ⟨d, y⟩ ≤ s_f on the dead hull.

  The items are the vertex items of `EL.Vx` (same regions, targets and constraints) with the two forms
    Q₀ = z² − β₀ (z + 1) + δ₀,  δ₀ = (2 n₀ + 1) Π (a + 1)(b + 1) − 1,
    Q_{L−2} = z² − β_{L−2} (z + 1) + δ_{L−2},  δ_{L−2} = (2 a Π' + 1)(b + 1) − 1
  appended to the constraints (`qxF`, nonnegative for W ≥ W*: `qxF_nonneg`).  Coverage (`coverOKF`): only the X / uT
  letters (maps 27..30, 32..34) at the stops τ ≥ 1, and only the three dead first points at τ = 0.
  `deadkey_bound` (m ≥ 1) and `deadkey_bound0` (m = 0): on the key of an actual path, ⟨d, y⟩ ≤ s_f for y ∈ H_d,m+1.
-/
import EnzymeLoadingLean.FFDead

namespace EL.FF
open EL EL.Path EL.Chain EL.S64 EL.Support EL.Letters EL.LGen EL.TailCov EL.Tails EL.KPCov EL.Vx EL.ULowM Finset

/-! ### the forms Q₀ and Q_{L−2} -/

def qxF (q : Rg) (todd : Bool) : List Expr :=
  [q.z * q.z - q.b0 todd * (q.z + 1) + ((2 * q.n0 + 1) * q.Pi * (q.a + 1) * (q.b + 1) - 1),
   q.z * q.z - q.bL2 todd * (q.z + 1) + ((2 * q.a * q.Pp + 1) * (q.b + 1) - 1)]

theorem qxF_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (q : Rg)
    (x : ℕ → ℝ) (hq : q.ev x = pathR n m W) (todd : Bool) (ht : todd = decide (Odd m)) :
    ∀ g ∈ qxF q todd, 0 ≤ g.eval x := by
  subst ht
  obtain ⟨-, -, eL2, e0, -⟩ := cutR_forms n m W
  have hb0 := internal_bounds n hn m W hW 0 (by omega)
  have hbL2 := internal_bounds n hn m W hW (m + 1) (by omega)
  unfold Q at hb0 hbL2
  have ez : q.z.eval x = W + 1 := by have := congrArg RgR.z hq; simpa [Rg.ev, pathR] using this
  have ea : q.a.eval x = n (m + 1) := by have := congrArg RgR.a hq; simpa [Rg.ev, pathR] using this
  have eb : q.b.eval x = n (m + 2) := by have := congrArg RgR.b hq; simpa [Rg.ev, pathR] using this
  have en0 : q.n0.eval x = n 0 := by have := congrArg RgR.n0 hq; simpa [Rg.ev, pathR] using this
  have ePi : q.Pi.eval x = Pim n m := by have := congrArg RgR.Pi hq; simpa [Rg.ev, pathR] using this
  have ePp : q.Pp.eval x = (n 0 + 1) * Pim n m := by rw [ev_Pp, hq]; simp [RgR.Pp, pathR]
  have eb0 : (q.b0 (decide (Odd m))).eval x = beta n (m + 3) 0 := by rw [ev_b0, hq, e0]
  have ebL2 : (q.bL2 (decide (Odd m))).eval x = beta n (m + 3) (m + 1) := by rw [ev_bL2, hq, eL2]
  have ed0 : delta n (m + 3) 0 = (2 * n 0 + 1) * Pim n m * (n (m + 1) + 1) * (n (m + 2) + 1) - 1 := by
    unfold delta M Pi Pim; rw [prI_self, prI_m3 n 1 m (by omega)]; ring
  have edL2 : delta n (m + 3) (m + 1) = (2 * n (m + 1) * ((n 0 + 1) * Pim n m) + 1) * (n (m + 2) + 1) - 1 := by
    unfold delta M Pi Pim
    rw [prI_zero n (m + 1) (by omega), show m + 3 = m + 2 + 1 by omega, prI_succ n (m + 1 + 1) (m + 2) (by omega),
      show m + 1 + 1 = m + 2 by omega, prI_self]; ring
  intro g hg
  simp only [qxF, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · simp only [Expr.eval_add', Expr.eval_sub', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one, Nat.cast_ofNat,
      ez, eb0, en0, ePi, ea, eb]
    rw [ed0] at hb0; nlinarith
  · simp only [Expr.eval_add', Expr.eval_sub', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one, Nat.cast_ofNat,
      ez, ebL2, ePp, ea, eb]
    rw [edL2] at hbL2; nlinarith

/-! ### the dead items -/

def qxOf (key : Bool × Bool × Bool × Bool) (it : Item) : List Expr :=
  let todd := !key.1
  if it.kind = 0 then (if todd then qxF rgU true else qxF (rgD (rdOf 1) false true) false)
  else if it.kind = 1 then qxF rgU todd
  else qxF (rgD (rdOf it.sl) todd it.tauodd) todd

def ineqF (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (it : Item) : Expr × List Expr :=
  ((ineq sf s1p s2p key it).1, (ineq sf s1p s2p key it).2 ++ qxOf key it)

def itemOKF (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (it : Item) (D : Nat)
    (cert : List (Nat × Poly)) : Bool :=
  let fg := ineqF sf s1p s2p key it
  certOK fg.1.toPoly (fg.2.map Expr.toPoly) D (cert.map (fun q => ([q.1], q.2)))

def letCoverF (es : List Entry) (kind : Nat) (tauodd : Bool) (sl : Nat) (e1 e2 : Bool) : Bool :=
  (List.range 37).all (fun i => !(xL.contains i) || es.any (fun e => e.1.kind == kind && e.1.tauodd == tauodd &&
    e.1.sl == sl && decide (e.1.li < 37) && domBy e1 e2 i e.1.li))

def ptCoverF (es : List Entry) (e1 e2 : Bool) : Bool :=
  (List.range 3).all (fun k => es.any (fun e => e.1.kind == 1 && pdom e1 e2 k e.1.pt))

def coverOKF (key : Bool × Bool × Bool × Bool) (es : List Entry) : Bool :=
  let todd := !key.1
  let g1 := key.2.1
  let g2 := key.2.2.1
  letCoverF es 0 false 0 g1 g2 && ptCoverF es (if todd then g1 else !g1) (if todd then g2 else !g2) &&
    [false, true].all (fun tauodd =>
      let e1 := if tauodd == todd then !g1 else g1
      let e2 := if tauodd == todd then !g2 else g2
      (needSl todd tauodd).all (fun sl => letCoverF es 2 tauodd sl e1 e2 && (sl != 1 || h0Cover es tauodd e1 e2)))

def entryOKF (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (es : List Entry) : Bool :=
  decide (key.2.1 ≠ key.2.2.1) && coverOKF key es && es.all (fun e => itemOKF sf s1p s2p key e.1 e.2.1 e.2.2)

theorem itemOKF_sound (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (it : Item) (D : Nat)
    (cert : List (Nat × Poly)) (h : itemOKF sf s1p s2p key it D cert = true) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ g ∈ (ineqF sf s1p s2p key it).2, 0 ≤ g.eval x) : 0 ≤ (ineqF sf s1p s2p key it).1.eval x := by
  unfold itemOKF at h
  have hg' : ∀ g ∈ (ineqF sf s1p s2p key it).2.map Expr.toPoly, 0 ≤ Poly.eval x g := by
    intro g hgm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hgm
    rw [Expr.eval_toPoly]; exact hg e he
  have := certOK_sound x hx _ _ hg' D _ h
  rwa [Expr.eval_toPoly] at this

/-! ### m = 0 -/

def ineq0F (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (it : Item) : Expr × List Expr :=
  ((ineq0 sf s1p s2p key it).1, (ineq0 sf s1p s2p key it).2 ++ qxF rgU0 false)

def itemOK0F (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (it : Item) (D : Nat)
    (cert : List (Nat × Poly)) : Bool :=
  let fg := ineq0F sf s1p s2p key it
  certOK fg.1.toPoly (fg.2.map Expr.toPoly) D (cert.map (fun q => ([q.1], q.2)))

def coverOK0F (key : Bool × Bool × Bool × Bool) (es : List Entry) : Bool :=
  let g1 := key.2.1
  let g2 := key.2.2.1
  (List.range 37).all (fun i => !(xL.contains i) || es.any (fun e => e.1.kind == 3 && decide (e.1.li < 37) &&
    domBy g1 g2 i e.1.li)) &&
  es.all (fun e => !(e.1.kind == 3) || ((letOf e.1.li).gc == 0 && (letOf e.1.li).gn == 0) ||
    (List.range 9).all (fun k => es.any (fun e' => e'.1.kind == 3 && e'.1.li == e.1.li &&
      pdom (if gpos (letOf e.1.li) then g1 else !g1) (if gpos (letOf e.1.li) then g2 else !g2) k e'.1.pt))) &&
  (List.range 3).all (fun k => es.any (fun e => e.1.kind == 4 && pdom (!g1) (!g2) k e.1.pt))

def entryOK0F (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (es : List Entry) : Bool :=
  decide (key.2.1 ≠ key.2.2.1) && coverOK0F key es && es.all (fun e => itemOK0F sf s1p s2p key e.1 e.2.1 e.2.2)

theorem itemOK0F_sound (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (it : Item) (D : Nat)
    (cert : List (Nat × Poly)) (h : itemOK0F sf s1p s2p key it D cert = true) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ g ∈ (ineq0F sf s1p s2p key it).2, 0 ≤ g.eval x) : 0 ≤ (ineq0F sf s1p s2p key it).1.eval x := by
  unfold itemOK0F at h
  have hg' : ∀ g ∈ (ineq0F sf s1p s2p key it).2.map Expr.toPoly, 0 ≤ Poly.eval x g := by
    intro g hgm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hgm
    rw [Expr.eval_toPoly]; exact hg e he
  have := certOK_sound x hx _ _ hg' D _ h
  rwa [Expr.eval_toPoly] at this

section stopsF

variable (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (hm1 : 1 ≤ m) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
  (sf s1p s2p : List (Int × Nat)) (hf : PG S3 14 sf) (h1p : PG S3 14 s1p) (h2p : PG S3 14 s2p)
  (g1 g2 big : Bool) (es : List Entry)
  (hE : entryOKF sf s1p s2p (decide (Odd (m + 1)), g1, g2, big) es = true)
  (hg1 : g1 = decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s1p))
  (hg2 : g2 = decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p))
  (hbig : big = decide (|-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p| ≤ |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|))

include hn hm1 hW hf h1p h2p hE hg1 hg2 hbig

/-- shared: the entry's parts, the moduli and the item certificate on any region point with the path values -/
theorem entry_partsF :
    g1 ≠ g2 ∧ coverOKF (decide (Odd (m + 1)), g1, g2, big) es = true ∧
      ∀ e ∈ es, itemOKF sf s1p s2p (decide (Odd (m + 1)), g1, g2, big) e.1 e.2.1 e.2.2 = true := by
  simp only [entryOKF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hE
  exact ⟨hE.1.1, hE.1.2, hE.2⟩

theorem big_nonnegF :
    0 ≤ (if big then |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p| else |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|) -
      (if big then |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p| else |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|) := by
  have key : ∀ A1 A2 : ℝ, 0 ≤ (if decide (A1 ≤ A2) then A2 else A1) - (if decide (A1 ≤ A2) then A1 else A2) := by
    intro A1 A2; by_cases h : A1 ≤ A2
    · simp only [decide_eq_true h, ite_true]; linarith
    · simp only [decide_eq_false h, Bool.false_eq_true, ite_false]; linarith [not_le.1 h]
  rw [hbig]; exact key _ _

/-- the certified inequality of an item at a region point (fields = path values), as f − C ≥ 0 -/
theorem item_atF (e : Entry) (he : e ∈ es) (q : Rg) (G : List Expr) (C : Expr × Expr → Expr) (X : List Expr)
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (hq : q.ev x = pathR n m W) (hG : ∀ g ∈ G, 0 ≤ g.eval x)
    (hX : ∀ g ∈ X, 0 ≤ g.eval x) (hQ : ∀ g ∈ qxOf (decide (Odd (m + 1)), g1, g2, big) e.1, 0 ≤ g.eval x)
    (hshape : ineq sf s1p s2p (decide (Odd (m + 1)), g1, g2, big) e.1 = mkI sf s1p s2p g1 g2 big q G C X) :
    (C (absd q s1p s2p g1 g2)).eval x ≤ kEval (tv (n (m + 2)) (n (m + 3)) W) sf := by
  obtain ⟨-, -, hall⟩ := entry_partsF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
  obtain ⟨ea1, ea2⟩ := ad_eval n m W q x hq s1p s2p h1p h2p g1 g2 hg1 hg2
  have hgs := mkI_gens sf s1p s2p g1 g2 big q G C X x hG hX _ _ ea1 ea2 (abs_nonneg _) (abs_nonneg _)
    (big_nonnegF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig)
  rw [← hshape] at hgs
  have hgs' : ∀ g ∈ (ineqF sf s1p s2p (decide (Odd (m + 1)), g1, g2, big) e.1).2, 0 ≤ g.eval x := by
    intro g hg; simp only [ineqF, List.mem_append] at hg
    rcases hg with hg | hg
    · exact hgs g hg
    · exact hQ g hg
  have := itemOKF_sound sf s1p s2p _ e.1 e.2.1 e.2.2 (hall e he) x hx hgs'
  simp only [ineqF] at this
  rw [hshape, mkI_eval] at this
  have eb : q.b.eval x = n (m + 2) := by have := congrArg RgR.b hq; simpa [Rg.ev, pathR] using this
  have ec : q.c.eval x = n (m + 3) := by have := congrArg RgR.c hq; simpa [Rg.ev, pathR] using this
  have ez : q.z.eval x = W + 1 := by have := congrArg RgR.z hq; simpa [Rg.ev, pathR] using this
  rw [kz_eval x q.b q.c q.z _ _ W eb ec ez sf hf] at this
  linarith

/-- the region point of the stop on L − 2: its letter bound in path terms -/
theorem letB_pathF (q : Rg) (x : ℕ → ℝ) (hq : q.ev x = pathR n m W) (j : Fin 37) (pe : Bool) :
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
theorem stopL2F :
    NCd n m (sgnR g1 |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|, sgnR g2 |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|) ≤
      kEval (tv (n (m + 2)) (n (m + 3)) W) sf := by
  obtain ⟨hne, hcov, -⟩ := entry_partsF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
  have hlc : letCoverF es 0 false 0 g1 g2 = true := by
    simp only [coverOKF, Bool.and_eq_true] at hcov; exact hcov.1.1
  unfold NCd; apply Finset.sup'_le; intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hxi : xL.contains i.val = true := hi
  have hc := List.all_eq_true.1 hlc i.val (List.mem_range.2 i.isLt)
  simp only [hxi, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hc
  obtain ⟨e, he, ⟨⟨⟨⟨hk, -⟩, -⟩, hj⟩, hd⟩⟩ := hc
  set j : Fin 37 := ⟨e.1.li, hj⟩
  have hb := big_nonnegF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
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
    have := item_atF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig e he _ _ _ _ _
      (xD_nonneg n hn m W hW 1 1 hs) hq hG (by simp)
      (by intro g hg; apply qxF_nonneg n hn m W hW _ _ hq _ hdm.symm; rw [hpar] at hg; simpa [qxOf, hk] using hg) hshape
    rw [letB_pathF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig _ _ hq j true] at this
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
    have := item_atF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig e he _ _ _ _ _
      (xU_nonneg n hn m W hW) hq hG (xU_S0 n hn m hm1 W)
      (by intro g hg; apply qxF_nonneg n hn m W hW _ _ hq _ hdm.symm; rw [hpar] at hg; simpa [qxOf, hk] using hg) hshape
    rw [letB_pathF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig _ _ hq j false] at this
    rw [hdm]; exact this

/-- **the stop on 0** -/
theorem stop0F :
    CstD n 0 (m + 1) (sgnR g1 |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|,
      sgnR g2 |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|) ≤ kEval (tv (n (m + 2)) (n (m + 3)) W) sf := by
  obtain ⟨hne, hcov, -⟩ := entry_partsF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
  set A1 := |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|
  set A2 := |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|
  set f := kEval (tv (n (m + 2)) (n (m + 3)) W) sf
  set todd := decide (Odd m)
  set e1 := if todd then g1 else !g1
  set e2 := if todd then g2 else !g2
  have hpc : ptCoverF es e1 e2 = true := by
    simp only [coverOKF, Bool.and_eq_true, todd_eq] at hcov; exact hcov.1.2
  rw [CstD_closed n 0 (m + 1) _ (Nat.zero_le _), CstD_self, if_pos rfl, seg_cut n 0 m (Nat.zero_le _),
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
  have hpt : ∀ k < 3, (a + 1) * Λ * ip (sgnR e1 A1, sgnR e2 A2) (ptR k (n 0)) + rest ≤ f := by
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
    have hc := item_atF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig e he _ _ _ _ _
      (xU_nonneg n hn m W hW) hq hG (xU_S0 n hn m hm1 W)
      (by intro g hg; apply qxF_nonneg n hn m W hW _ _ hq todd rfl
          have h0 : e.1.kind ≠ 0 := by omega
          simpa [qxOf, h0, hk1, todd_eq, todd] using hg) hshape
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
  have hpt' : ∀ k < 3, ip (sgnR e1 A1, sgnR e2 A2) (ptR k (n 0)) ≤ (f - rest) / ((a + 1) * Λ) := by
    intro k hk; rw [le_div_iff₀ hΛ]; have := hpt k hk; linarith
  have hh : h0d (n 0) (sgnR e1 A1, sgnR e2 A2) ≤ (f - rest) / ((a + 1) * Λ) :=
    max_le (max_le (hpt' 0 (by norm_num)) (hpt' 1 (by norm_num))) (hpt' 2 (by norm_num))
  have := mul_le_mul_of_nonneg_left hh (le_of_lt hΛ)
  rw [mul_div_cancel₀ _ (ne_of_gt hΛ)] at this
  have hexp : (a + 1) * Λ * h0d (n 0) (sgnR e1 A1, sgnR e2 A2) + Pn * (a + (a + 1) * So) + Pq * ((a + 1) * Sp) =
      (a + 1) * Λ * h0d (n 0) (sgnR e1 A1, sgnR e2 A2) + rest := by simp only [rest]; ring
  linarith

/-- **the stops on 1 ≤ τ ≤ m** -/
theorem stopTauF (τ : ℕ) (h1 : 1 ≤ τ) (h2 : τ ≤ m) :
    CstD n τ (m + 1) (sgnR g1 |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|,
      sgnR g2 |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|) ≤ kEval (tv (n (m + 2)) (n (m + 3)) W) sf := by
  obtain ⟨hne, hcov, -⟩ := entry_partsF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
  set A1 := |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p|
  set A2 := |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|
  set f := kEval (tv (n (m + 2)) (n (m + 3)) W) sf
  set todd := decide (Odd m)
  set tauodd := decide (Odd τ)
  set e1 := if tauodd == todd then !g1 else g1
  set e2 := if tauodd == todd then !g2 else g2
  set sl := slOf m τ
  obtain ⟨hs, hmem, hsle⟩ := slOf_ok m τ h1 h2
  have hcv : letCoverF es 2 tauodd sl e1 e2 = true ∧ (sl = 1 → h0Cover es tauodd e1 e2 = true) := by
    simp only [coverOKF, Bool.and_eq_true, todd_eq, List.all_eq_true] at hcov
    have := hcov.2 tauodd (by cases tauodd <;> simp) sl hmem
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    exact ⟨this.1, fun h => this.2.resolve_left (fun h' => h' h)⟩
  rw [CstD_closed n τ (m + 1) _ (by omega), CstD_self, if_neg (by omega), seg_cut n τ m h2, flip_sgn,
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
    have hc := item_atF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig e he _ _ _ _ _
      (xD_nonneg n hn m W hW τ sl hs) hq hG (by simp)
      (by intro g hg; apply qxF_nonneg n hn m W hW _ _ hq todd rfl
          have hk0 : e.1.kind ≠ 0 := by omega
          have hk1 : e.1.kind ≠ 1 := by omega
          simpa [qxOf, hk0, hk1, todd_eq, ht, hsl, q, r, todd] using hg) hshape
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
  have hNC : NCd n (τ - 1) (sgnR e1 A1, sgnR e2 A2) ≤ (f - rest) / ((a + 1) * Λ) := by
    unfold NCd; apply Finset.sup'_le; intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hxi : xL.contains i.val = true := hi
    have hc := List.all_eq_true.1 hcv.1 i.val (List.mem_range.2 i.isLt)
    simp only [hxi, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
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
    · have hb := big_nonnegF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
      have k2 := K_le_letB n hn (τ - 1) j e1 e2 (by simp only [e1, e2]; cases (tauodd == todd) <;> simpa) A1 A2
        (abs_nonneg _) (abs_nonneg _) big hb
      rw [show τ - 1 + 1 = τ by omega, par_pred τ h1] at k2
      refine le_trans k2 (div_bound _ _ _ _ hP ?_)
      have := hitem e he hk ht hsl
      rw [if_neg hs1, hje] at this
      exact this
  have := mul_le_mul_of_nonneg_left hNC (le_of_lt hP)
  rw [mul_div_cancel₀ _ (ne_of_gt hP)] at this
  have hexp : (a + 1) * Λ * NCd n (τ - 1) (sgnR e1 A1, sgnR e2 A2) + Pn * (a + (a + 1) * E2 n τ m) +
      Pq * ((a + 1) * E1 n τ m) = (a + 1) * Λ * NCd n (τ - 1) (sgnR e1 A1, sgnR e2 A2) + rest := by
    simp only [rest]; ring
  linarith

end stopsF

/-- **h_{m+1}(d) ≤ s_f on a key certified by a vertex entry** -/
theorem deadkey_bound (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (hm1 : 1 ≤ m) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (sf s1p s2p : List (Int × Nat)) (hf : PG S3 14 sf) (h1p : PG S3 14 s1p) (h2p : PG S3 14 s2p)
    (g1 g2 big : Bool) (es : List Entry)
    (hE : entryOKF sf s1p s2p (decide (Odd (m + 1)), g1, g2, big) es = true)
    (hg1 : g1 = decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s1p))
    (hg2 : g2 = decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p))
    (hbig : big = decide (|-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p| ≤ |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|)) :
    ∀ y ∈ Hd n (m + 1), ip (-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p, -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p) y ≤
      kEval (tv (n (m + 2)) (n (m + 3)) W) sf := by
  intro y hy
  obtain ⟨hne, -, -⟩ := entry_partsF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
  set d1 := -kEval (tv (n (m + 2)) (n (m + 3)) W) s1p
  set d2 := -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p
  have hd : (d1, d2) = (sgnR g1 |d1|, sgnR g2 |d2|) := by
    rw [hg1, hg2]; exact Prod.ext (dir_sgn d1) (dir_sgn d2)
  have hopp : Opp (d1, d2) := by
    unfold Opp; simp only
    by_cases h1 : 0 ≤ d1 <;> by_cases h2 : 0 ≤ d2
    · exact absurd (by rw [hg1, hg2]; simp [h1, h2]) hne
    · nlinarith [not_le.1 h2]
    · nlinarith [not_le.1 h1]
    · exact absurd (by rw [hg1, hg2]; simp [h1, h2]) hne
  have hc := dead_le n hn (m + 1) y hy (d1, d2) hopp
  obtain ⟨τ, hτ, hB⟩ := dead_stop n hn (m + 1) (d1, d2)
  refine le_trans hc (le_trans hB ?_)
  rw [hd]
  rcases Nat.lt_or_eq_of_le hτ with hlt | rfl
  · rcases Nat.eq_zero_or_pos τ with rfl | hpos
    · exact stop0F n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
    · exact stopTauF n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig τ hpos (by omega)
  · rw [CstD_self, if_neg (by omega), Nat.add_sub_cancel]
    exact stopL2F n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig

/-- **h₁(d) ≤ s_f on a key certified at m = 0** -/
theorem deadkey_bound0 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (W : ℝ) (hW : WstarT n (0 + 4) ≤ W)
    (sf s1p s2p : List (Int × Nat)) (hf : PG S3 14 sf) (h1p : PG S3 14 s1p) (h2p : PG S3 14 s2p)
    (g1 g2 big : Bool) (es : List Entry) (hE : entryOK0F sf s1p s2p (true, g1, g2, big) es = true)
    (hg1 : g1 = decide (0 ≤ -kEval (tv (n 2) (n 3) W) s1p))
    (hg2 : g2 = decide (0 ≤ -kEval (tv (n 2) (n 3) W) s2p))
    (hbig : big = decide (|-kEval (tv (n 2) (n 3) W) s1p| ≤ |-kEval (tv (n 2) (n 3) W) s2p|)) :
    ∀ y ∈ Hd n 1, ip (-kEval (tv (n 2) (n 3) W) s1p, -kEval (tv (n 2) (n 3) W) s2p) y ≤ kEval (tv (n 2) (n 3) W) sf := by
  intro y hy
  simp only [entryOK0F, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hE
  obtain ⟨⟨hne, hcov⟩, hall⟩ := hE
  simp only [coverOK0F, Bool.and_eq_true] at hcov
  obtain ⟨⟨hcl, hch⟩, hcp⟩ := hcov
  set d1 := -kEval (tv (n 2) (n 3) W) s1p
  set d2 := -kEval (tv (n 2) (n 3) W) s2p
  set A1 := |d1|
  set A2 := |d2|
  set f := kEval (tv (n 2) (n 3) W) sf
  have hq := rgU0_ev n W
  have hx := x0_nonneg n hn W hW
  have hG := gU0_nonneg n hn W hW
  obtain ⟨ea1, ea2⟩ := ad_eval n 0 W rgU0 (x0 n W) hq s1p s2p h1p h2p g1 g2 hg1 hg2
  have eb : rgU0.b.eval (x0 n W) = n 2 := by simp [rgU0, x0]
  have ec : rgU0.c.eval (x0 n W) = n 3 := by simp [rgU0, x0]
  have ez : rgU0.z.eval (x0 n W) = W + 1 := by simp [rgU0, x0]
  have ea : rgU0.a.eval (x0 n W) = n 1 := by simp [rgU0, x0]
  have en0 : rgU0.n0.eval (x0 n W) = n 0 := by simp [rgU0, x0]
  have hbn : 0 ≤ (if big then A2 else A1) - (if big then A1 else A2) := by
    rw [hbig]; by_cases h : A1 ≤ A2
    · simp only [decide_eq_true h, ite_true]; linarith
    · simp only [decide_eq_false h, Bool.false_eq_true, ite_false]; linarith [not_le.1 h]
  -- every certified item: C ≤ f
  have hitem : ∀ e ∈ es, (ineq0 sf s1p s2p (true, g1, g2, big) e.1).1.eval (x0 n W) ≥ 0 := by
    intro e he
    have hQ0 : ∀ g ∈ qxF rgU0 false, 0 ≤ g.eval (x0 n W) := qxF_nonneg n hn 0 W hW rgU0 (x0 n W) hq false rfl
    have := itemOK0F_sound sf s1p s2p _ e.1 e.2.1 e.2.2 (hall e he) _ hx (by
      intro g hg
      simp only [ineq0F, List.mem_append] at hg
      rcases hg with hg | hg
      · revert g; unfold ineq0
        split_ifs
        · exact mkI_gens sf s1p s2p g1 g2 big rgU0 gU0 _ [] (x0 n W) hG (by simp) A1 A2 ea1 ea2 (abs_nonneg _)
            (abs_nonneg _) hbn
        · exact mkI_gens sf s1p s2p g1 g2 big rgU0 gU0 _ [] (x0 n W) hG (by simp) A1 A2 ea1 ea2 (abs_nonneg _)
            (abs_nonneg _) hbn
      · exact hQ0 g hg)
    simpa [ineq0F] using this
  have hfe : (kz sf rgU0.b rgU0.c (rgU0.z - 1)).eval (x0 n W) = f := kz_eval _ _ _ _ _ _ W eb ec ez sf hf
  have hd : (d1, d2) = (sgnR g1 A1, sgnR g2 A2) := by
    rw [hg1, hg2]; exact Prod.ext (dir_sgn d1) (dir_sgn d2)
  have hopp : Opp (d1, d2) := by
    unfold Opp; simp only
    by_cases h1 : 0 ≤ d1 <;> by_cases h2 : 0 ≤ d2
    · exact absurd (by rw [hg1, hg2]; simp [h1, h2]) hne
    · nlinarith [not_le.1 h2]
    · nlinarith [not_le.1 h1]
    · exact absurd (by rw [hg1, hg2]; simp [h1, h2]) hne
  have hc := dead_le n hn 1 y hy (d1, d2) hopp
  obtain ⟨τ, hτ, hB⟩ := dead_stop n hn 1 (d1, d2)
  refine le_trans hc (le_trans hB ?_)
  rw [hd]
  rcases Nat.lt_or_eq_of_le hτ with hlt | rfl
  · -- the stop on 0
    obtain rfl : τ = 0 := by omega
    have hflip : flipPow (1 - 0) (sgnR g1 A1, sgnR g2 A2) = (sgnR (!g1) A1, sgnR (!g2) A2) := by
      rw [flip_sgn]; rfl
    rw [CstD_closed n 0 1 _ (Nat.zero_le _), CstD_self, if_pos rfl, seg_cut n 0 0 le_rfl, hflip]
    obtain ⟨hneg, hpos⟩ := neg_pos_parts g1 g2 hne A1 A2 (abs_nonneg _) (abs_nonneg _)
    rw [hneg, hpos]
    have eL : Lam n 0 0 = 1 := by simp [Lam, prI_self]
    have e1 : E1 n 0 0 = 0 := by simp [E1, WSI_empty]
    have e2 : E2 n 0 0 = 0 := by simp [E2, WSI_empty]
    rw [eL, e1, e2]
    set Pn := if g1 then A2 else A1
    have ha : 0 < n 1 + 1 := by linarith [hn 1]
    have hpt : ∀ k < 3, (n 1 + 1) * ip (sgnR (!g1) A1, sgnR (!g2) A2) (ptR k (n 0)) + n 1 * Pn ≤ f := by
      intro k hk
      have hc := List.all_eq_true.1 hcp k (List.mem_range.2 hk)
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨e, he, hk4, hd'⟩ := hc
      have hdom := ip_pt_dom (!g1) (!g2) A1 A2 (n 0) (abs_nonneg _) (abs_nonneg _) (hn 0) k e.1.pt hd'
      have hi := hitem e he
      have h3 : e.1.kind ≠ 3 := by omega
      simp only [ineq0, h3, ite_false, mkI_eval, hfe, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one,
        eval_h0v, ea, en0, ea1, ea2, PnE] at hi
      have hPn : (if g1 then (absd rgU0 s1p s2p g1 g2).2 else (absd rgU0 s1p s2p g1 g2).1).eval (x0 n W) = Pn := by
        show _ = (if g1 then A2 else A1)
        cases g1 <;> simp only [ite_true, ite_false, Bool.false_eq_true, ea1, ea2] <;> rfl
      rw [hPn] at hi
      have := mul_le_mul_of_nonneg_left hdom (le_of_lt ha)
      linarith
    have hpt' : ∀ k < 3, ip (sgnR (!g1) A1, sgnR (!g2) A2) (ptR k (n 0)) ≤ (f - n 1 * Pn) / (n 1 + 1) := by
      intro k hk; rw [le_div_iff₀ ha]; have := hpt k hk; linarith
    have hh : h0d (n 0) (sgnR (!g1) A1, sgnR (!g2) A2) ≤ (f - n 1 * Pn) / (n 1 + 1) :=
      max_le (max_le (hpt' 0 (by norm_num)) (hpt' 1 (by norm_num))) (hpt' 2 (by norm_num))
    have := mul_le_mul_of_nonneg_left hh (le_of_lt ha)
    rw [mul_div_cancel₀ _ (ne_of_gt ha)] at this
    linarith
  · -- the stop on 1
    rw [CstD_self, if_neg (by omega)]
    show NCd n 0 (sgnR g1 A1, sgnR g2 A2) ≤ f
    unfold NCd; apply Finset.sup'_le; intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hxi : xL.contains i.val = true := hi
    have hc := List.all_eq_true.1 hcl i.val (List.mem_range.2 i.isLt)
    simp only [hxi, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hc
    obtain ⟨e, he, ⟨⟨hk3, hj⟩, hdm⟩⟩ := hc
    set j : Fin 37 := ⟨e.1.li, hj⟩
    have k1 := K_dom n hn 0 i j g1 g2 A1 A2 (abs_nonneg _) (abs_nonneg _) hdm
    refine le_trans k1 ?_
    have hje : letOf e.1.li = L j := letOf_L j
    -- the certified value of an item of kind 3 with the letter j
    have hval : ∀ e' ∈ es, e'.1.kind = 3 → e'.1.li = e.1.li →
        letH0R (L j) (n 1) (n 0) g1 g2 A1 A2 e'.1.pt ≤ f := by
      intro e' he' hk' hli
      have hi := hitem e' he'
      simp only [ineq0, hk', ite_true, mkI_eval, hfe, eval_letH0, ea, en0, ea1, ea2, hli, hje] at hi
      linarith
    apply K_le_letH0 n hn j g1 g2 A1 A2 f
    intro k hk
    have hch' := List.all_eq_true.1 hch e he
    simp only [hk3, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hch'
    rcases hch' with hz | hcv
    · have := hval e he hk3 rfl
      have heq : letH0R (L j) (n 1) (n 0) g1 g2 A1 A2 k = letH0R (L j) (n 1) (n 0) g1 g2 A1 A2 e.1.pt := by
        rw [← hje]; simp [letH0R, hz.1, hz.2]
      rw [heq]; exact this
    · have hk2 := List.all_eq_true.1 hcv k (List.mem_range.2 hk)
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hk2
      obtain ⟨e', he', ⟨⟨hk', hli⟩, hpd⟩⟩ := hk2
      rw [hje] at hpd
      exact le_trans (letH0R_dom j (n 1) (n 0) (hn 1) (hn 0) g1 g2 A1 A2 (abs_nonneg _) (abs_nonneg _) k e'.1.pt hpd)
        (hval e' he' hk' hli)

end EL.FF
